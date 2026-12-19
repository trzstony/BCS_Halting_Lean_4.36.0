#!/usr/bin/env python3
"""Audit already-built proof artifacts; this script never runs lake build."""

import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--available", action="store_true",
                        help="audit a compiled subset; never label its results comprehensive")
    parser.add_argument("--manifest", type=Path,
                        help="optionally save source/olean SHA-256 and module names (TSV)")
    parser.add_argument("--lake", default="lake", help="Lake binary to use")
    parser.add_argument("--scanner", type=Path,
                        help="optional native executable from WholeProjectAxiomAudit.lean")
    parser.add_argument("--plan-only", action="store_true",
                        help="print ownership strata without importing Lean artifacts")
    args = parser.parse_args()

    formal = Path(__file__).resolve().parents[1]
    root = formal / "Papers" / "LowTotalDegree"
    build = formal / ".lake" / "build" / "lib" / "lean"
    include, unavailable = [], []
    for src in sorted(root.rglob("*.lean")):
        relative = src.relative_to(formal)
        if any(p.lower().startswith(("checkpoint", "draft")) for p in relative.parts[2:]):
            continue
        olean = build / relative.with_suffix(".olean")
        private = olean.with_suffix(".olean.private")
        stale = src.stat().st_mtime_ns > min(
            (p.stat().st_mtime_ns if p.is_file() else 0) for p in (olean, private))
        if stale:
            unavailable.append(relative.as_posix())
            continue
        include.append((".".join(relative.with_suffix("").parts), src, olean, private))

    print(f"Scope: {len(include)} compiled modules, {len(unavailable)} missing or stale,"
          " under Papers/LowTotalDegree (checkpoint/draft paths excluded).", flush=True)
    if unavailable:
        for name in unavailable:
            print(f"  unavailable: {name}", flush=True)
        if not args.available:
            print("Full audit not run: finish the pinned Lake build first.", flush=True)
            return 2
        print("PARTIAL ARTIFACT AUDIT only (does not cover all source modules).", flush=True)
    else:
        print("Full project artifact audit (not a manuscript correspondence claim).", flush=True)

    project_import = re.compile(
        r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?"
        r"(Papers\.LowTotalDegree(?:\.[A-Za-z0-9_]+)+)")
    imports = {
        module: set(project_import.findall(src.read_text(encoding="utf-8")))
        for module, src, *_ in include
    }
    closed = set(imports)
    while True:
        reduced = {module for module in closed if imports[module] <= closed}
        if reduced == closed:
            break
        closed = reduced
    before = len(include)
    if before != len(closed):
        if not args.available:
            print("Unexpected project dependencies outside the audit inventory.", flush=True)
            return 2
        include = [item for item in include if item[0] in closed]
        print(f"Compiled subset with available project imports: {len(include)} "
              f"({before - len(include)} additional modules omitted).", flush=True)

    # These two vendored versions independently compile but redeclare Cslib names.
    legacy = {m for m in closed if m.startswith("Papers.LowTotalDegree.FSBackport")}
    newer = {m for m in closed
             if m.startswith("Papers.LowTotalDegree.CslibPolishchukSpielman.")}
    def backwards(seed):
        result = set(seed)
        while True:
            step = result | {m for m in closed if imports[m] & result}
            if step == result:
                return result
            result = step

    legacy_users, newer_users = backwards(legacy), backwards(newer)
    overlap = legacy_users & newer_users
    if overlap:
        print(f"Conflicting vendor strata in the same source closure: {sorted(overlap)}",
              flush=True)
        return 2
    strata = [("main-and-backport", closed - newer_users), ("newer-cslib", newer_users)]
    strata = [(label, members) for label, members in strata if members]
    for label, members in strata:
        print(f"Disjoint audit stratum {label}: {len(members)} owned modules.", flush=True)
    if args.plan_only:
        print("Plan only: no Lean artifacts imported.", flush=True)
        return 0

    def snapshot():
        return tuple((st.st_size, st.st_mtime_ns, st.st_ino)
                     for _, *paths in include for path in paths for st in (path.stat(),))

    initial = snapshot()
    if args.manifest:
        def digest(path: Path) -> str:
            h = hashlib.sha256()
            with path.open("rb") as f:
                for block in iter(lambda: f.read(1024 * 1024), b""):
                    h.update(block)
            return h.hexdigest()
        ownership = {m: label for label, members in strata for m in members}
        rows = ["module\tstratum\tsource_sha256\tolean_sha256\tolean_private_sha256"]
        for module, src, olean, private in include:
            rows.append("\t".join((module, ownership[module], digest(src),
                                   digest(olean), digest(private))))
        args.manifest.write_text("\n".join(rows) + "\n", encoding="utf-8")

    totals, axioms = [0] * 8, set()
    with tempfile.TemporaryDirectory(prefix="lean-whole-project-audit-") as tmp:
        for label, members in strata:
            manifest = Path(tmp) / f"{label}.modules"
            summary = Path(tmp) / f"{label}.tsv"
            manifest.write_text("".join(f"{m}\n" for m in sorted(members)), encoding="utf-8")
            scanner = ([str(args.scanner.resolve())] if args.scanner else
                       ["lean", "--run", "Verification/WholeProjectAxiomAudit.lean"])
            run = subprocess.run([args.lake, "env", *scanner, manifest, summary],
                                 cwd=formal, check=False)
            if initial != snapshot():
                print("Artifact/source paths changed during the audit; results are invalid. "
                      "Rerun after the build stops changing them.", flush=True)
                return 2
            if run.returncode != 0:
                return run.returncode
            row = summary.read_text(encoding="utf-8").rstrip("\n").split("\t")
            counts = list(map(int, row[:8]))
            if len(row) != 9 or counts[0] != len(members):
                print(f"Invalid Lean audit summary for {label}.", flush=True)
                return 2
            totals = [x + y for x, y in zip(totals, counts)]
            axioms.update(x for x in row[8].split(",") if x)
    if not strata or totals[0] != len(include):
        print("Audit strata do not cover the selected source modules.", flush=True)
        return 2
    print(f"Aggregate: {totals[0]} selected modules; {totals[1]} with owned declarations; "
          f"{totals[2]} project declarations; {totals[3]} private names.")
    print(f"Aggregate kinds: {totals[4]} theorems; {totals[5]} definitions; "
          f"{totals[6]} opaques; {totals[7]} project axioms; "
          f"{totals[2] - sum(totals[4:])} other kernel declarations.")
    print(f"Aggregate transitive axiom union: {sorted(axioms)}")
    print("Artifact/source snapshot unchanged throughout the audit.", flush=True)
    print("PARTIAL AUDIT PASS" if unavailable else "FULL PROJECT AXIOM AUDIT PASS", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
