#!/usr/bin/env python3
"""Audit frozen Halting-LCS endpoints in bounded groups of imports.

This fallback never compiles or seeds project modules. All fresh modules
must already exist as exact, strictly checked serial/seeder checkpoints.
It uses the unchanged project's replay key format and independently
validates the entire source closure before printing a release marker.
"""
from __future__ import annotations
import argparse
from collections import defaultdict
import fcntl
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from corollary_release_plan import ROOT, PRODUCER, PAPERS, digest, read_config
import replay_corollary_endpoints as serial
from seed_corollary_checkpoints import needs_serial, work_plan

ERROR = re.compile(r"^.*: error:", re.M)
COLLISION = re.compile(r"^.*: error: import [A-Za-z0-9_.]+ failed, environment already contains '[^']+' from [A-Za-z0-9_.]+$", re.M)

def namespace_conflict(output: str) -> bool:
    return len(COLLISION.findall(output)) == len(ERROR.findall(output)) == 1

def audit_names(lean_output: str, expected: set[str]) -> None:
    found = {}
    for dep, axiom_names, clean in serial.AXIOMS.findall(lean_output):
        name = dep or clean
        if name in found:
            raise ValueError(f"Duplicate axiom inventory for {name}.")
        found[name] = {x.strip() for x in axiom_names.split(",") if x.strip()}
    if set(found) != expected or any(not names <= serial.ALLOWED for names in found.values()):
        raise ValueError(f"Missing, extraneous, or nonstandard axiom inventory: {found}")
    if "sorryAx" in lean_output or ERROR.search(lean_output):
        raise ValueError("Audit output contains a proof or elaboration failure.")

def audit_batches(groups, limit, attempt):
    """A failed large import is split only for a verified resource failure."""
    count = 0
    def one(batch):
        nonlocal count
        modules = list(batch)
        declarations = [e for entries in batch.values() for e in entries]
        output = attempt(modules, declarations)
        if output.returncode:
            if len(modules) > 1 and (needs_serial(output) or namespace_conflict(output.stdout)):
                reason = "Resource limit" if needs_serial(output) else "Recognized shared-name import collision"
                print(f"{reason} for {len(modules)} imports; retrying in isolated smaller batches.", flush=True)
                half = len(modules)//2
                for case in (modules[:half],modules[half:]):
                    one({m:batch[m] for m in case})
                return
            print(output.stdout, end="", flush=True)
            raise SystemExit("Batched endpoint audit failed; no release marker issued.")
        audit_names(output.stdout,set(declarations))
        print(output.stdout, end="", flush=True)
        count += len(declarations)
    names = list(groups)
    for i in range(0,len(names),limit):
        one({m:groups[m] for m in names[i:i+limit]})
    return count

def require_fresh_closure(a, cfg, baseline, checkpoint, lean, version, pin, wrapper, temp):
    out, prior = temp/"fresh", temp/"prior"
    out.mkdir()
    prior.mkdir()
    overlays = [x.resolve() for x in a.papers_overlay]
    overlays += [PRODUCER/"general-law", PRODUCER/"nonhyperlinear-overlay",
        ROOT/"literal-tests/.joint-library", ROOT/"checked-modules", PAPERS/".lake/build/lib/lean"]
    serial.overlay_papers(out, overlays)
    closure, _, missing, awaiting, reused = work_plan(
        a,cfg,baseline,out,prior,checkpoint,lean,version,pin,wrapper)
    if missing or awaiting or reused == 0:
        first = list(missing)[:5]
        raise SystemExit(f"Missing {len(missing)} freshly checked modules "
            f"({first}); {len(awaiting)} cached dependents are not usable. Run replay/seeder first.")
    return closure, out, prior, reused

def verify_loaded_checkpoints(out: Path, checkpoint: Path) -> int:
    """Recheck linked artifact bytes after all batches; the replay lock is held."""
    roots = set()
    for path in out.rglob("*.olean"):
        if not path.is_symlink():
            continue
        linked = path.resolve()
        if linked.parent.parent != checkpoint:
            continue
        record = json.loads((linked.parent/"manifest.json").read_text())
        if record["key"] != linked.parent.name or record["artifacts"] != serial.artifacts(linked):
            raise ValueError(f"Checkpoint changed while auditing {path.relative_to(out)}.")
        roots.add(record["key"])
    return len(roots)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--config", type=Path, default=ROOT/"COROLLARY_ENDPOINTS.json")
    p.add_argument("--baseline", type=Path, default=ROOT/"BASELINE-SOURCE-SHA256SUMS")
    p.add_argument("--plan", type=Path, default=ROOT/"COROLLARY_SOURCE_CLOSURE.json")
    p.add_argument("--checkpoint-dir", type=Path, required=True)
    p.add_argument("--papers-overlay", type=Path, action="append", default=[])
    p.add_argument("--clean-local", action="store_true")
    p.add_argument("--time", default="600s")
    p.add_argument("--memory", default="6400")
    p.add_argument("--modules-per-batch", type=int, choices=range(1,9), default=3)
    a = p.parse_args()
    cfg = read_config(a.config) # never accept --partial or a missing MIP claim
    baseline = serial.read_baseline(a.baseline)
    configsha = serial.file_digest(a.config)
    basesha = serial.file_digest(a.baseline)
    manifest = PAPERS/"lake-manifest.json"
    pin = serial.file_digest(manifest)
    if pin != cfg["lake_manifest_sha256"]:
        raise SystemExit("Pinned Lake manifest does not match configuration.")
    lean = ROOT/"toolchain/bin/lean"
    version = subprocess.check_output([lean,"--version"],text=True)
    if not all(x in version for x in ("version 4.36.0", "611c117bfaf7")):
        raise SystemExit("Lean pin mismatch.")
    wrapper, lock = PRODUCER/"lean-joint.sh", PRODUCER/"serial-strict.sh"
    immutable = [manifest,lean,wrapper,Path(serial.__file__),ROOT/"corollary_release_plan.py",
        ROOT/"seed_corollary_checkpoints.py",PAPERS/"lean-toolchain"]
    pinned_bytes = {f:serial.file_digest(f) for f in immutable}
    checkpoint = a.checkpoint_dir.resolve(strict=True)
    if checkpoint.stat().st_mode & 0o077:
        raise SystemExit("The replay checkpoint directory must be private (mode 0700).")
    # Match cache/Lean locking order of the primary runner.
    with (checkpoint/".lock").open("a") as cache_lock:
        try:
            fcntl.flock(cache_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit("Another replay owns this cache. Let it finish first.")
        with tempfile.TemporaryDirectory() as tmp:
            temp = Path(tmp)
            closure,out,prior,reused = require_fresh_closure(
                a,cfg,baseline,checkpoint,lean,version,pin,wrapper,temp)
            encoded = (json.dumps(closure,indent=2,sort_keys=True)+"\n").encode()
            plansha = digest(encoded)
            # Pin the log to the same manifest/closure format as the serial gate.
            a.plan.write_bytes(encoded)
            print(version.rstrip(),flush=True)
            print(f"COROLLARY_INPUT_CONFIG_SHA256 {configsha}",flush=True)
            print(f"COROLLARY_SOURCE_CLOSURE_SHA256 {plansha}",flush=True)
            print(f"COROLLARY_LAKE_MANIFEST_SHA256 {pin}",flush=True)
            env = os.environ.copy()
            env["NATIVE_LEAN_OVERLAY"] = os.pathsep.join(map(str,[out,prior,PRODUCER/"general-law"]))
            grouped = defaultdict(list)
            for claim in cfg["claims"].values():
                grouped[claim["module"]].append(claim["theorem"])
            # The closure's topological order groups related modules and
            # keeps the batching deterministic regardless of JSON key order.
            groups = {m["module"]:grouped[m["module"]] for m in closure["modules"]
                if m["module"] in grouped}
            if set(groups) != set(grouped):
                raise SystemExit("An endpoint module is missing from the frozen source closure.")
            audit = temp/"CorollaryEndpointAudit.lean"
            def run(modules, decls):
                print("Audit imports: "+", ".join(modules),flush=True)
                lines = [f"import {m}" for m in modules]
                for t in decls:
                    lines += [f"#check {t}",f"#print axioms {t}"]
                audit.write_text("\n".join(lines)+"\n")
                cmd = [str(lock),"timeout",a.time,str(wrapper),"-M",a.memory,f"--root={temp}",str(audit)]
                return subprocess.run(cmd,cwd=PRODUCER,env=env,text=True,
                    stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            count = audit_batches(groups,a.modules_per_batch,run)
            if count != len(cfg["claims"]):
                raise SystemExit("Audit did not cover the exact configured endpoint list.")
            if (serial.file_digest(a.config) != configsha
                or serial.file_digest(a.plan) != plansha
                or serial.file_digest(a.baseline) != basesha
                or any(serial.file_digest(f) != h for f,h in pinned_bytes.items())
                or any(serial.file_digest(ROOT/i["source"]) != i["sha256"] for i in closure["modules"])):
                raise SystemExit("Pinned inputs changed during audit; no marker issued.")
            if verify_loaded_checkpoints(out,checkpoint) != reused:
                raise SystemExit("Missing or substituted strict project artifact; no marker issued.")
            print(f"COROLLARY_REPLAY_REBUILT 0; CHECKPOINT_VERIFIED {reused}; AUDIT_BATCHED",flush=True)
            print(f"{serial.MARKER} config={configsha} closure={plansha} endpoints={count} "
                  f"fresh_modules={reused}",flush=True)

if __name__ == "__main__":
    main()
