#!/usr/bin/env python3
"""Fresh replay and strict transitive audit of a configured all-corollary release.

The pinned earlier library/cache is a prerequisite, exactly as in the original
two-endpoint release. Source paths and hashes, not artifact names, determine
which new or changed module must be rebuilt in this isolated release layer.
"""
from __future__ import annotations
import argparse
import hashlib
import fcntl
import json
import shutil
import os
import re
import subprocess
import tempfile
from pathlib import Path

from corollary_release_plan import ROOT, PRODUCER, PAPERS, digest, plan, read_config

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]|'([^']+)' does not depend on any axioms")
MARKER = "FULL_COROLLARY_AUDIT_PASS"

def read_baseline(path: Path) -> dict[str, str]:
    found = {}
    for line in path.read_text().splitlines():
        h, src = line.split("  ", 1)
        if not re.fullmatch(r"[0-9a-f]{64}", h) or src in found:
            raise ValueError("Invalid baseline source manifest")
        found[src] = h
    return found

def overlay_papers(target: Path, sources: list[Path]):
    # Lean currently resolves these namespace trees by prefix; join them
    # first so an earlier partial Papers tree cannot hide a later artifact.
    for source in sources:
        for p in (source/"Papers").rglob("*"):
            if not p.is_file() or not (".olean" in p.name or p.suffix in (".ilean", ".ir")):
                continue
            q = target / p.relative_to(source)
            q.parent.mkdir(parents=True, exist_ok=True)
            if not q.exists():
                q.symlink_to(p.resolve())

# These are the prebuilt staging trees actually used by lean-joint.sh
# for the pinned original replay. No unrelated/workstation artifacts are searched.
BASELINE_ALIASES = [ROOT / p for p in (
    "local-word-forward/build-final", "weighted-row-copy/build",
    "compact-affine/build", "native-local-templates/emitter-build",
    "native-weighted-law/.build",
)]

def prior_artifact(source: Path, module_path: Path) -> Path | None:
    staged = [p/module_path for p in BASELINE_ALIASES]
    if module_path.name in {"NativeKernelParameters.olean", "NativeKernelGrid.olean"}:
        staged.append(PRODUCER/module_path)
    for path in [source.with_suffix(".olean"), *staged]:
        if path.is_file():
            return path
    return None

COMPANIONS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean")

def file_digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def artifacts(path: Path) -> dict[str, str]:
    return {ext: file_digest(path.with_suffix(ext)) for ext in COMPANIONS
            if path.with_suffix(ext).is_file()}

def stable_key(x) -> str:
    return digest(json.dumps(x, sort_keys=True, separators=(",", ":")).encode())

def checkpoint_get(directory: Path, key: str, target: Path) -> bool:
    entry = directory / key
    try:
        meta = json.loads((entry / "manifest.json").read_text())
        checks = meta["artifacts"]
        if (meta["key"] != key or not isinstance(checks, dict)
                or ".olean" not in checks or not set(checks) <= set(COMPANIONS)):
            return False
        actual = artifacts(entry / "artifact.olean")
        if actual != checks:
            return False
        for ext in checks:
            target.with_suffix(ext).symlink_to((entry / ("artifact" + ext)).resolve())
        return True
    except (OSError, ValueError, KeyError, TypeError):
        return False

def checkpoint_put(directory: Path, key: str, target: Path) -> None:
    checks = artifacts(target)
    if ".olean" not in checks:
        raise RuntimeError("Lean succeeded without producing its expected artifact.")
    size = sum(target.with_suffix(ext).stat().st_size for ext in checks)
    if shutil.disk_usage(directory).free < size + 512 * 1024**2:
        raise RuntimeError("Not enough space for a safe persistent replay checkpoint.")
    entry = directory / key
    pending = Path(tempfile.mkdtemp(prefix=".building-", dir=directory))
    try:
        for ext in checks:
            shutil.copyfile(target.with_suffix(ext), pending / ("artifact" + ext))
        (pending / "manifest.json").write_text(json.dumps({"key": key, "artifacts": checks},
            sort_keys=True)+"\n")
        if entry.exists():
            shutil.rmtree(entry)
        pending.replace(entry)
    finally:
        if pending.exists():
            shutil.rmtree(pending)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--config", type=Path, default=ROOT/"COROLLARY_ENDPOINTS.json")
    p.add_argument("--baseline", type=Path, default=ROOT/"BASELINE-SOURCE-SHA256SUMS")
    p.add_argument("--plan", type=Path, default=ROOT/"COROLLARY_SOURCE_CLOSURE.json")
    p.add_argument("--time", default="240s")
    p.add_argument("--memory", default="6400")
    p.add_argument("--papers-overlay", type=Path, action="append", default=[])
    p.add_argument("--clean-local", action="store_true",
        help="Rebuild all native project modules rather than reusing unchanged prior-release native artifacts.")
    p.add_argument("--checkpoint-dir", type=Path,
        help="Private content-addressed store for artifacts produced by this strict replay.")
    p.add_argument("--partial", action="store_true",
        help="Permit a provisional configuration without MIP; never emits the final release marker.")
    a = p.parse_args()
    cfg, baseline = read_config(a.config, partial=a.partial), read_baseline(a.baseline)
    closure = plan(cfg)
    encoded = (json.dumps(closure, indent=2, sort_keys=True)+"\n").encode()
    a.plan.write_bytes(encoded)
    configsha = digest(a.config.read_bytes())
    plansha = digest(encoded)
    pin = digest((PAPERS/"lake-manifest.json").read_bytes())
    if pin != cfg["lake_manifest_sha256"]:
        raise SystemExit("The Lake manifest no longer matches the configured dependency pin.")
    lean = ROOT/"toolchain/bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True)
    if not all(x in version for x in ("version 4.36.0", "611c117bfaf7")):
        raise SystemExit("The configured toolchain is not the pinned Lean 4.36.0 release.")
    print(version.rstrip(), flush=True)
    print(f"COROLLARY_INPUT_CONFIG_SHA256 {configsha}", flush=True)
    print(f"COROLLARY_SOURCE_CLOSURE_SHA256 {plansha}", flush=True)
    print(f"COROLLARY_LAKE_MANIFEST_SHA256 {pin}", flush=True)
    checkpoint = None
    lock_fd = None
    if a.checkpoint_dir is not None:
        checkpoint = a.checkpoint_dir.resolve()
        checkpoint.mkdir(mode=0o700, parents=True, exist_ok=True)
        if checkpoint.stat().st_mode & 0o077:
            raise SystemExit("The replay checkpoint directory must be private (mode 0700).")
        lock_fd = (checkpoint / ".lock").open("a")
        fcntl.flock(lock_fd, fcntl.LOCK_EX)
    with tempfile.TemporaryDirectory() as temp:
        temp = Path(temp)
        out = temp/"fresh"
        prior = temp/"prior"
        out.mkdir()
        prior.mkdir()
        overlays = [x.resolve() for x in a.papers_overlay]
        overlays += [PRODUCER/"general-law", PRODUCER/"nonhyperlinear-overlay", ROOT/"literal-tests/.joint-library",
            ROOT/"checked-modules", PAPERS/".lake/build/lib/lean"]
        overlay_papers(out, overlays)
        env = os.environ.copy()
        env["NATIVE_LEAN_OVERLAY"] = os.pathsep.join(map(str,
            [out, prior, PRODUCER/"general-law"]))
        wrapper = PRODUCER/"lean-joint.sh"
        lock = PRODUCER/"serial-strict.sh"
        changed = set()
        def run(src, root, target=None, capture=False, port=False):
            cmd = [str(lock), "timeout", a.time, str(wrapper), "-M", a.memory,
                f"--root={root}"]
            # The unchanged mirrored Vidick dependency sources intentionally
            # keep their original lint configuration. They are still checked
            # by the kernel; no exception is made in endpoint axiom checks.
            if port:
                cmd += ["-DwarningAsError=false"]
            if target is not None:
                cmd += ["-o", str(target)]
            cmd += [str(src)]
            return subprocess.run(cmd, cwd=PRODUCER, env=env, check=True,
                text=True, stdout=subprocess.PIPE if capture else None).stdout
        actual_count = reused_count = 0
        keys = {}
        pinned = None
        if checkpoint is not None:
            pinned = stable_key({
                "format": 1, "lean": file_digest(lean), "version": version,
                "manifest": pin, "baseline": file_digest(a.baseline),
                "driver": file_digest(Path(__file__)), "planner": file_digest(ROOT/"corollary_release_plan.py"),
                "command": file_digest(wrapper), "toolchain": file_digest(PAPERS/"lean-toolchain"),
            })
            external_roots = [out, PAPERS/".lake/build/lib/lean"]
            external_roots += sorted((PAPERS/".lake/packages").glob("*/.lake/build/lib/lean"))
            external_roots += [ROOT/"toolchain/lib/lean"]
            for external in closure["external"]:
                artifact = Path(*external.split(".")).with_suffix(".olean")
                candidate = next((r/artifact for r in external_roots if (r/artifact).is_file()), None)
                if candidate is None:
                    raise SystemExit(f"Cannot fingerprint pinned external import {external}.")
                keys[external] = stable_key({"pin": pinned, "module": external,
                    "artifacts": artifacts(candidate)})

        for item in closure["modules"]:
            name, kind = item["module"], item["kind"]
            source, source_root = ROOT/item["source"], ROOT/item["root"]
            dest = Path(*name.split(".")).with_suffix(".olean")
            basis = None
            if checkpoint is not None:
                basis = {"pin": pinned, "source": item,
                    "deps": [(d, keys[d]) for d in item["imports"]]}
            if kind == "papers":
                if not (out/dest).exists():
                    raise SystemExit(f"Missing pinned Papers prerequisite {name}; build it using Lake.")
                if checkpoint is not None:
                    keys[name] = stable_key({"basis": basis, "kind": "pinned-papers",
                        "artifacts": artifacts(out/dest)})
                continue
            native_olean = prior_artifact(source, dest)
            rebuild = (kind == "port" or a.clean_local or native_olean is None
                or baseline.get(item["source"]) != item["sha256"]
                or any(dep in changed for dep in item["imports"]))
            if not rebuild:
                prepared = prior/dest
                prepared.parent.mkdir(parents=True, exist_ok=True)
                prepared.symlink_to(native_olean.resolve())
                for ext in (".olean.private", ".olean.server", ".ir", ".ilean"):
                    companion = native_olean.with_suffix(ext)
                    if companion.is_file():
                        (prior/dest).with_suffix(ext).symlink_to(companion.resolve())
                if checkpoint is not None:
                    keys[name] = stable_key({"basis": basis, "kind": "pinned-baseline",
                        "artifacts": artifacts(native_olean)})
                continue
            changed.add(name)
            target = out/dest
            target.parent.mkdir(parents=True, exist_ok=True)
            key = None
            if checkpoint is not None:
                key = stable_key({"basis": basis, "kind": "strict-fresh",
                    "warnings_are_errors": kind != "port"})
                keys[name] = key
                if checkpoint_get(checkpoint, key, target):
                    reused_count += 1
                    print(f"Reusing strictly replayed {name} ({key})", flush=True)
                    continue
            print(f"Replaying {name} ({item['source']})", flush=True)
            run(source, source_root, target, port=(kind == "port"))
            if checkpoint is not None:
                if file_digest(source) != item["sha256"]:
                    raise SystemExit(f"Source changed while compiling {name}.")
                checkpoint_put(checkpoint, key, target)
            actual_count += 1
        ep = cfg["claims"]
        audit = temp/"CorollaryEndpointAudit.lean"
        lines = [f"import {mod}" for mod in sorted({v["module"] for v in ep.values()})]
        for v in ep.values():
            lines.extend([f"#check {v['theorem']}", f"#print axioms {v['theorem']}"])
        audit.write_text("\n".join(lines)+"\n")
        audit_output = run(audit, temp, capture=True)
        print(audit_output, end="", flush=True)
        seen = {}
        for dep, axiom_names, clean in AXIOMS.findall(audit_output):
            seen[dep or clean] = {x.strip() for x in axiom_names.split(",") if x.strip()}
        expected = {x["theorem"] for x in ep.values()}
        if set(seen) != expected or any(not ax <= ALLOWED for ax in seen.values()):
            raise SystemExit(f"Missing or nonstandard axioms: {seen}")
        # A pinned lean Std/Mathlib build may contain their own declarations
        # with different axioms, but no exported result may depend on them.
        if any(digest((ROOT/i["source"]).read_bytes()) != i["sha256"] for i in closure["modules"]):
            raise SystemExit("A source changed during the audited replay. Re-run.")
        if digest(a.config.read_bytes()) != configsha or digest(a.plan.read_bytes()) != plansha:
            raise SystemExit("Configuration/source plan changed during replay. Re-run.")
        print(f"COROLLARY_REPLAY_REBUILT {actual_count}; CHECKPOINT_VERIFIED {reused_count}", flush=True)
        tag = "PROVISIONAL_COROLLARY_AUDIT_PASS" if a.partial else MARKER
        print(f"{tag} config={configsha} closure={plansha} endpoints={len(expected)} "
              f"fresh_modules={actual_count + reused_count}", flush=True)

if __name__ == "__main__":
    main()
