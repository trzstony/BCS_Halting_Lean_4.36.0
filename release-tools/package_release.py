#!/usr/bin/env python3
"""Build a source-only archive after the entire clean replay has passed."""
import argparse
import csv
import hashlib
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DRIVER = ROOT / "drafts/c107-replay"
OVERLAYS = ("c101-source-runtime", "c102-source-runtime", "c103-cook-levin-source",
            "c107-answer-log", "c107-replay")
EXTS = {".lean", ".md", ".py", ".sh", ".toml", ".json", ".txt", ".sha256", ".log"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def die(reason):
    raise SystemExit(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def checked(path, marker):
    content = path.read_text()
    if marker not in content:
        die(f"Required result missing in {path}: {marker}")
    return content


def count_audit(source, log):
    queries = len(re.findall(r"(?m)^\s*#print axioms\s", source.read_text()))
    results = log.read_text()
    values = re.findall(r"depends on axioms:\s*\[([^]]*)\]", results)
    empty = len(re.findall("does not depend on any axioms", results))
    if not queries or len(values) + empty != queries:
        die(f"Missing or extra axiom reports in {log}")
    for value in values:
        if {name.strip() for name in value.split(",") if name.strip()} - ALLOWED:
            die(f"Nonstandard axiom in {log}")
    return queries


def selected(base):
    for path in sorted(base.rglob("*")):
        parts = path.relative_to(base).parts
        if any(part.startswith(".") or part.lower().startswith(("checkpoint", "draft")) for part in parts):
            continue
        if path.is_file() and not path.is_symlink() and (path.suffix in EXTS or
                path.name in {"LICENSE", "SHA256SUMS", "lean-toolchain"}):
            yield path


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("replay", type=Path)
    args.add_argument("run_log", type=Path)
    args.add_argument("archive", type=Path)
    p = args.parse_args()
    replay = p.replay.resolve()
    default = checked(replay / "default-lake.log", "Build completed successfully")
    audit = checked(replay / "whole-project-audit.log", "FULL PROJECT AXIOM AUDIT PASS")
    checked(p.run_log, f"Default build, both isolated ports, and full default artifact audit passed: {replay}")
    checked(ROOT / "projection-pcp-final-c109-dependencies.log",
            "NATIVE SHORT-ANSWER HARDNESS DEPENDENCY AUDIT PASS")
    vidick = ("ValueBridgeAxioms", "C84Axioms", "UniversalEndpointAxioms",
              "WirePromiseCompletenessAxioms", "WirePromiseTheoremAxioms")
    cook = (("c101-source-runtime", "TupleNativeLegacyRuntimeAxioms"),
            ("c101-source-runtime", "TupleNativePackedRuntimeAxioms"),
            ("c102-source-runtime", "TupleNativeSourceRuntimeC102Axioms"),
            ("c103-cook-levin-source", "TupleNativeCookLevinC103Axioms"),
            ("c107-replay", "TupleNativeCookLevinC107Axioms"))
    if sum(count_audit(ROOT / "vidick-value-port" / (n + ".lean"),
                       replay / "vidick-logs" / (n + ".log")) for n in vidick) != 41:
        die("Vidick axiom scope mismatch")
    if sum(count_audit(ROOT / "drafts" / d / (n + ".lean"),
                       replay / (n + ".log")) for d, n in cook) != 91:
        die("Cook–Levin axiom scope mismatch")

    formal = ROOT / "formal"
    sources = sorted(p for area in ("Papers", "ThirdParty", "Verification")
                     for p in selected(formal / area))
    sources += [formal / n for n in
                ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "OPTIMIZATION_LOG.md")]
    for n in ("README.md",):
        if (formal / n).is_file():
            sources.append(formal / n)
    sources += [ROOT / "revision-dec17/main.tex", ROOT / "vidick-value-port/PORT.md", Path(__file__)]
    sources += [p for name in OVERLAYS for p in selected(ROOT / "drafts" / name)]
    for inventory, folder in (("upstream-cook-levin.sha256", "upstream-mipre"),
                              ("vidick-value-port.sha256", "vidick-value-port")):
        base = ROOT / folder
        for line in (DRIVER / inventory).read_text().splitlines():
            hash_, name = line.split(maxsplit=1)
            path = base / name
            if sha(path.read_bytes()) != hash_:
                die(f"Pinned source changed: {path}")
            sources.append(path)
        for name in ("LICENSE", "LICENSE.md"):
            if (base / name).is_file():
                sources.append(base / name)
    entries = {p.resolve().relative_to(ROOT).as_posix(): p.read_bytes() for p in sources}
    inventory = replay / "whole-project-inventory.tsv"
    with inventory.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    if not rows:
        die("Empty whole-project audit inventory")
    for row in rows:
        name = "formal/" + row["module"].replace(".", "/") + ".lean"
        if name not in entries or sha(entries[name]) != row["source_sha256"]:
            die(f"Packaged source missing or changed: {name}")
    for line in (replay / "input-sha256.txt").read_text().splitlines():
        digest, location = line.split(maxsplit=1)
        name = Path(location).resolve().relative_to(ROOT).as_posix()
        if name not in entries or sha(entries[name]) != digest:
            die(f"Packaged pinned input missing or changed: {name}")

    def sanitized(path):
        return (path.read_text().replace(str(replay), "[replay output]")
                .replace(str(ROOT), "[project]").replace("/home/agent", "[builder home]")).encode()

    for log in sorted(replay.rglob("*.log")):
        if not log.is_symlink() and log.is_file():
            entries["verification-logs/clean/" + log.relative_to(replay).as_posix()] = sanitized(log)
    for file in (inventory, replay / "input-sha256.txt"):
        entries["verification-logs/clean/" + file.name] = sanitized(file)
    entries["verification-logs/clean/replay.log"] = sanitized(p.run_log)
    focus = ("projection-pcp-final-c109b-native.log", "projection-pcp-final-c109-dependencies.log",
             "projection-pcp-final-c109-axioms.log", "structure-sos-general-c109-native.log",
             "structure-general-c109-axioms.log", "abstract-sos-propertyT-c109-axioms.log",
             "blr-ambient-axioms.log", "blr-ambient-signs-c108-native.log",
             "tuple-native-raw-answer-axioms.log")
    for name in focus:
        entries["verification-logs/focused/" + name] = sanitized(ROOT / name)
    summary = [line for line in audit.splitlines() if line.startswith("Aggregate")]
    build = next(line for line in reversed(default.splitlines()) if "Build completed successfully" in line)
    about = """# BCS Halting: December 17 manuscript verification

- `revision-dec17/main.tex`: audited manuscript.
- `formal/Verification/MainTexCorrespondence.md`: exact statements and proof mapping.
- `formal/OPTIMIZATION_LOG.md`: mathematical proof improvements and open ideas.
- `verification-logs/`: clean-build evidence and focused audits.
- Continuous shared-seed measurable selection was excluded.

Run the reproducibility instructions in `drafts/c107-replay/README.md` with
Lean 4.36.0 and the pinned dependencies. The root sources were rebuilt with
no prior project artifacts. The dependency cache is not part of this archive.

"""
    entries["VERIFY.md"] = (about + build + "\n\n" + "\n".join(summary) + "\n").encode()
    entries["SOURCE-AND-LOG-SHA256SUMS"] = "".join(f"{sha(data)}  {name}\n"
                                                  for name, data in sorted(entries.items())).encode()
    with zipfile.ZipFile(p.archive, "x", zipfile.ZIP_DEFLATED, compresslevel=6) as z:
        for name, data in sorted(entries.items()):
            z.writestr(name, data)
    with zipfile.ZipFile(p.archive) as z:
        if z.testzip() is not None or set(z.namelist()) != set(entries):
            die("Archive validation failed")
    print(f"{len(entries)} verified archive entries; {p.archive.stat().st_size} bytes")


if __name__ == "__main__":
    main()
