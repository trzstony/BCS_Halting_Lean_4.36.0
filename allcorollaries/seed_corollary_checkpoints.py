#!/usr/bin/env python3
"""Optional two-job checkpoint seed, not a release audit or packager.

Run only after proof workers finish and don't launch next to a serial replay.
Artifacts are checked with the same Lean command, source pin and content
keys as replay_corollary_endpoints.py. That original program remains the
sole release marker authority and will re-audit every selected declaration.
"""
from __future__ import annotations
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from dataclasses import dataclass
import fcntl
import os
from pathlib import Path
import subprocess
import tempfile

import replay_corollary_endpoints as serial
from corollary_release_plan import ROOT, PRODUCER, PAPERS, digest, plan, read_config

MiB = 1024**2
MAX_JOBS = 2

@dataclass(frozen=True)
class Build:
    module: str
    source: Path
    source_root: Path
    target: Path
    source_sha: str
    key: str
    imports: tuple[str, ...]
    port: bool

def mem_available() -> int:
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) * 1024
    except (OSError, ValueError, IndexError):
        pass
    return 0

def needs_serial(result: subprocess.CompletedProcess) -> bool:
    return (result.returncode in {124, 134, 137, -6, -9}
            or "excessive memory consumption" in result.stdout
            or "(deterministic) timeout" in result.stdout)

def discard_outputs(target: Path) -> None:
    for ext in serial.COMPANIONS:
        target.with_suffix(ext).unlink(missing_ok=True)

def work_plan(a, cfg, baseline, out, prior, checkpoint, lean, version, pin, wrapper):
    """Same per-module key/data as the strict serial driver v1."""
    closure = plan(cfg)
    pinned = serial.stable_key({
        "format": 1, "lean": serial.file_digest(lean), "version": version,
        "manifest": pin, "baseline": serial.file_digest(a.baseline),
        "driver": serial.file_digest(Path(serial.__file__)), "planner": serial.file_digest(ROOT/"corollary_release_plan.py"),
        "command": serial.file_digest(wrapper), "toolchain": serial.file_digest(PAPERS/"lean-toolchain"),
    })
    external_roots = [out, PAPERS/".lake/build/lib/lean"]
    external_roots += sorted((PAPERS/".lake/packages").glob("*/.lake/build/lib/lean"))
    external_roots += [ROOT/"toolchain/lib/lean"]
    keys = {}
    for external in closure["external"]:
        artifact = Path(*external.split(".")).with_suffix(".olean")
        candidate = next((r/artifact for r in external_roots if (r/artifact).is_file()), None)
        if candidate is None:
            raise SystemExit(f"Cannot fingerprint pinned external import {external}.")
        keys[external] = serial.stable_key({"pin": pinned, "module": external,
            "artifacts": serial.artifacts(candidate)})
    changed = set()
    ready = set(keys)
    missing = {}
    awaiting = {}
    reused_count = 0
    for item in closure["modules"]:
        name, kind = item["module"], item["kind"]
        source, source_root = ROOT/item["source"], ROOT/item["root"]
        dest = Path(*name.split(".")).with_suffix(".olean")
        basis = {"pin": pinned, "source": item, "deps": [(d, keys[d]) for d in item["imports"]]}
        if kind == "papers":
            if not (out/dest).exists():
                raise SystemExit(f"Missing pinned Papers prerequisite {name}; build it using Lake.")
            keys[name] = serial.stable_key({"basis": basis, "kind": "pinned-papers",
                "artifacts": serial.artifacts(out/dest)})
            ready.add(name)
            continue
        native_olean = serial.prior_artifact(source, dest)
        rebuild = (kind == "port" or a.clean_local or native_olean is None
            or baseline.get(item["source"]) != item["sha256"]
            or any(dep in changed for dep in item["imports"]))
        if not rebuild:
            prepared = prior/dest
            prepared.parent.mkdir(parents=True, exist_ok=True)
            for ext in serial.COMPANIONS:
                companion = native_olean.with_suffix(ext)
                if companion.is_file():
                    prepared.with_suffix(ext).symlink_to(companion.resolve())
            keys[name] = serial.stable_key({"basis": basis, "kind": "pinned-baseline",
                "artifacts": serial.artifacts(native_olean)})
            ready.add(name)
            continue
        changed.add(name)
        target = out/dest
        target.parent.mkdir(parents=True, exist_ok=True)
        key = serial.stable_key({"basis": basis, "kind": "strict-fresh",
            "warnings_are_errors": kind != "port"})
        keys[name] = key
        if serial.checkpoint_get(checkpoint, key, target):
            if all(d in ready for d in item["imports"]):
                ready.add(name)
            else:
                # Lean loads transitive imports too. A validated cached
                # child's ancestors may need repair before another job can
                # safely import that child without reaching fallback paths.
                awaiting[name] = tuple(item["imports"])
            reused_count += 1
            continue
        missing[name] = Build(name, source, source_root, target, item["sha256"], key,
            tuple(item["imports"]), kind == "port")
    return closure, ready, missing, awaiting, reused_count

def seed(missing, ready, build, checkpoint, slots, light_memory, heavy_memory,
         admit, *, limit=None, awaiting=None):
    """The only place that marks a fresh module ready is after successful commit."""
    rebuilt = 0
    active = {}
    serial_retry = {}
    awaiting = awaiting or {}
    # A launch may commit only after previously scheduled dependencies are ready.
    def commit(b):
        nonlocal rebuilt
        if serial.file_digest(b.source) != b.source_sha:
            raise RuntimeError(f"Source changed while building {b.module}.")
        serial.checkpoint_put(checkpoint, b.key, b.target)
        ready.add(b.module)
        rebuilt += 1
        print(f"Seeded {b.module} ({b.key})", flush=True)
    with ThreadPoolExecutor(max_workers=MAX_JOBS) as pool:
        while missing or active or serial_retry or awaiting:
            # awaiting is in dependency order; a cache hit is not an
            # import-ready module while any required input is missing.
            for name,deps in list(awaiting.items()):
                if all(d in ready for d in deps):
                    ready.add(name)
                    del awaiting[name]
            if not (missing or active or serial_retry or awaiting):
                break
            if limit is not None and rebuilt >= limit and not active:
                return rebuilt
            if not active and serial_retry:
                name = next(iter(serial_retry))
                b = serial_retry.pop(name)
                print(f"Retrying alone at {heavy_memory} MiB: {b.module}", flush=True)
                result = build(b, heavy_memory)
                print(result.stdout, end="", flush=True)
                if result.returncode:
                    raise SystemExit(f"Strict serial retry failed: {name}")
                commit(b)
                continue
            if not serial_retry:
                low_mode = slots > 1 and admit() and all(cap == light_memory for _,cap in active.values())
                allowed = slots if low_mode else 1
                quota = allowed - len(active)
                cap = light_memory if low_mode else heavy_memory
                if limit is not None:
                    quota = min(quota, limit - rebuilt - len(active))
                viable = [b for b in missing.values() if all(d in ready for d in b.imports)]
                for b in viable[:max(0, quota)]:
                    del missing[b.module]
                    print(f"Building {b.module} (Lean limit {cap} MiB)", flush=True)
                    active[pool.submit(build, b, cap)] = (b,cap)
            if not active:
                raise RuntimeError("No dependency-ready project module; inspect closure ordering.")
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                b,cap = active.pop(future)
                result = future.result()
                print(result.stdout, end="", flush=True)
                if not result.returncode:
                    commit(b)
                elif cap != heavy_memory and needs_serial(result):
                    discard_outputs(b.target)
                    serial_retry[b.module] = b
                else:
                    raise SystemExit(f"Strict checkpoint seed failed: {b.module}")
    return rebuilt

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--config", type=Path, required=True)
    p.add_argument("--baseline", type=Path, default=ROOT/"BASELINE-SOURCE-SHA256SUMS")
    p.add_argument("--checkpoint-dir", type=Path, required=True)
    p.add_argument("--papers-overlay", type=Path, action="append", default=[])
    p.add_argument("--partial", action="store_true")
    p.add_argument("--clean-local", action="store_true")
    p.add_argument("--time", default="600s")
    p.add_argument("--jobs", type=int, choices=(1,2), default=2)
    p.add_argument("--light-memory", type=int, choices=range(3200,4201), default=3800,
        metavar="MiB (3200–4200)")
    p.add_argument("--heavy-memory", type=int, default=6400)
    p.add_argument("--limit", type=int, help="Stop after this many new checkpoints, for a pilot.")
    p.add_argument("--plan-only", action="store_true",
        help="Fingerprint and count missing builds; do not acquire the Lean lock or write artifacts.")
    a = p.parse_args()
    if a.limit is not None and a.limit < 1:
        raise SystemExit("A build pilot needs a positive limit.")
    cfg, baseline = read_config(a.config, partial=a.partial), serial.read_baseline(a.baseline)
    configsha = serial.file_digest(a.config)
    pin = serial.file_digest(PAPERS/"lake-manifest.json")
    if pin != cfg["lake_manifest_sha256"]:
        raise SystemExit("Pinned Lake manifest does not match configuration.")
    lean = ROOT/"toolchain/bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True)
    if not all(x in version for x in ("version 4.36.0", "611c117bfaf7")):
        raise SystemExit("Lean pin mismatch.")
    wrapper = PRODUCER/"lean-joint.sh"
    checkpoint = a.checkpoint_dir.resolve()
    checkpoint.mkdir(mode=0o700, parents=True, exist_ok=True)
    if checkpoint.stat().st_mode & 0o077:
        raise SystemExit("The replay checkpoint directory must be private (mode 0700).")
    with (checkpoint/".lock").open("a") as checkpoint_lock:
        # Ordered exactly like the serial replay. Never wait while holding
        # the Lean lock if another process owns the checkpoint lock.
        try:
            fcntl.flock(checkpoint_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit("An existing replay owns the checkpoint cache. Let it finish first.")
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            out, prior = temp/"fresh", temp/"prior"
            out.mkdir()
            prior.mkdir()
            overlays = [x.resolve() for x in a.papers_overlay]
            overlays += [PRODUCER/"general-law", PRODUCER/"nonhyperlinear-overlay",
                ROOT/"literal-tests/.joint-library", ROOT/"checked-modules", PAPERS/".lake/build/lib/lean"]
            serial.overlay_papers(out, overlays)
            env = os.environ.copy()
            env["NATIVE_LEAN_OVERLAY"] = os.pathsep.join(map(str, [out, prior, PRODUCER/"general-law"]))
            closure, ready, missing, awaiting, existing = work_plan(a,cfg,baseline,out,prior,checkpoint,lean,version,pin,wrapper)
            print(f"{len(missing)} modules to build; {existing} existing valid fresh checkpoints.", flush=True)
            if a.plan_only:
                return
            if not missing:
                return
            def run(b, cap):
                cmd = ["timeout", a.time, str(wrapper), "-M", str(cap), f"--root={b.source_root}"]
                if b.port:
                    cmd += ["-DwarningAsError=false"]
                cmd += ["-o", str(b.target), str(b.source)]
                return subprocess.run(cmd, cwd=PRODUCER, env=env, text=True,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            queue = PRODUCER/".lean-strict.queue"
            if queue.exists() and any(queue.iterdir()):
                raise SystemExit("Other strict jobs are queued. Wait until the proof workers finish.")
            with (PRODUCER/".lean-strict.lock").open("a") as lean_lock:
                try:
                    fcntl.flock(lean_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    raise SystemExit("Another strict Lean job is active. Wait until it finishes.")
                # -M limits Lean's allocation, not total process RSS. Keep a
                # conservative initial admission reserve. Once admitted, the
                # scheduler will stop adding a second job when machine memory is low.
                avail = mem_available()
                slots = a.jobs if avail >= (a.light_memory*2+950)*MiB else 1
                print(f"Admission: {avail//MiB} MiB available, max {slots} job(s).", flush=True)
                rebuilt = seed(missing, ready, run, checkpoint, slots, a.light_memory,
                    a.heavy_memory, lambda: mem_available() >= (a.light_memory+850)*MiB,
                    limit=a.limit, awaiting=awaiting)
            if (serial.file_digest(a.config) != configsha or any(serial.file_digest(ROOT/i["source"]) != i["sha256"]
                    for i in closure["modules"])):
                raise SystemExit("Source/config changed during seeding. Replan before relying on checkpoints.")
            print(f"Strict checkpoint seed finished: {rebuilt} new, {existing} previously validated.")
            print("Run the original integrated replay; this seed does not certify any endpoint.")

if __name__ == "__main__":
    main()
