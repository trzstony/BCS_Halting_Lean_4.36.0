#!/usr/bin/env python3
"""Replay the strict default build, Cook–Levin and Vidick ports, and axiom inventories."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
GOAL = HERE.parents[1]
FORMAL = GOAL / "formal"
LEAN_VERSION = "leanprover/lean4:v4.36.0"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MANIFEST_SHA256 = "b0df67ee404977ed75c3d7b36f666f28bc39b79cbbf1ce22cea16c07ce2f690c"
MIPRE_COMMIT = "5926bdff5db621f44682a101007ef2fe3ae8d970"
ROOTS = ("MIPRE.TM.CookLevin.Padded", "MIPRE.TM.Interp.Run",
         "MIPRE.TM.MultiInput.OneInputEquiv")
UNMODIFIED = {"MIPRE.Tactics", "MIPRE.Foundations.Cost.Basic",
              "MIPRE.Foundations.Cost.Encoding", "MIPRE.Foundations.SAT.Circuit"}
GETD = {"MIPRE.TM.CookLevin.LayoutProg", "MIPRE.TM.CookLevin.Decoupled",
        "MIPRE.TM.CookLevin.Padded"}
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?"
                    r"([A-Za-z0-9_.]+)", re.MULTILINE)
STRICT = ["-DwarningAsError=true", "-Dwarn.sorry=true", "-DautoImplicit=false",
          "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
          "-Dweak.linter.flexible=true", "-Dweak.linter.mathlibStandardSet=true",
          "-Dweak.linter.sorryStatement=true", "-Dweak.linter.structurePropField=true",
          "-Dweak.linter.style.header=false", "-Dweak.linter.style.longFile=1500",
          "-Dweak.linter.style.longFileDefValue=1500"]
AXIOM_WHITELIST = {"propext", "Classical.choice", "Quot.sound"}
DRAFTS = GOAL / "drafts"
C101 = DRAFTS / "c101-source-runtime"
C102 = DRAFTS / "c102-source-runtime"
C103 = DRAFTS / "c103-cook-levin-source"
C107 = DRAFTS / "c107-answer-log" / "Papers" / "LowTotalDegree"
VIDICK_AUDITS = ("ValueBridgeAxioms", "C84Axioms", "UniversalEndpointAxioms",
                 "WirePromiseCompletenessAxioms", "WirePromiseTheoremAxioms")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_sums(base, manifest):
    files = set()
    for line in manifest.read_text().splitlines():
        digest, filename = line.split(maxsplit=1)
        relative = Path(filename)
        require(not relative.is_absolute() and ".." not in relative.parts,
                f"Unsafe checksum path in {manifest}: {filename}")
        p = base / relative
        require(p.is_file() and sha(p) == digest, f"Checksum mismatch or missing file: {p}")
        files.add(relative)
    return files


def modpath(module):
    return Path(*module.split(".")).with_suffix(".lean")


def upstream_plan(root):
    ordered, seen = [], set()

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        source = root / modpath(module)
        require(source.is_file(), f"Pinned MIPRE input missing: {source}")
        for dependency in IMPORT.findall(source.read_text()):
            if dependency.startswith("MIPRE."):
                visit(dependency)
        ordered.append(module)

    for target in (*sorted(UNMODIFIED), *ROOTS):
        visit(target)
    return ordered


def overlay_plan():
    c101 = ("LegacyMachine", "LegacyOneInput", "LegacyResources", "MIPREGates",
            "LegacyInputTape", "LegacyPackInputs", "MIPREInterpreter")
    # These C102 modules are replaced by, or conflict with, the actual Run imported in C103.
    superseded = {"MIPREImportedSim", "MIPREEval", "MIPREPolyTime"}
    c107 = ("MIPRELogResources", "MIPRELogCircuit", "MIPRELogProtocol", "MIPRELogBudget")
    manifests = lambda d: [line.split()[0] for line in
                           (d / "strict-direct-manifest.txt").read_text().splitlines() if line]
    sources = [(C101, n) for n in c101]
    sources += [(C102, n) for n in manifests(C102) if n not in superseded]
    sources += [(C103, n) for n in manifests(C103)]
    sources += [(C107, n) for n in c107]
    sources = [d / f"TupleNative{n}.lean" for d, n in sources]
    staged = {p.stem for p in sources}
    seen = set()
    for source in sources:
        require(source.is_file(), f"Checkpoint source missing: {source}")
        require(source.stem not in seen, f"Duplicate overlay module: {source.stem}")
        dependencies = {m.rsplit(".", 1)[-1] for m in IMPORT.findall(source.read_text())
                        if m.startswith("Papers.LowTotalDegree.")}
        outstanding = (dependencies & staged) - seen
        require(not outstanding, f"Overlay imports are not ordered at {source}: {outstanding}")
        seen.add(source.stem)
    return sources


def vidick_plan(root):
    """Close the five exact port audits over source imports, in dependency order."""
    audits = [root / modpath(m) for m in VIDICK_AUDITS]
    ordered, seen, active = [], set(), set()

    def visit(module):
        if module.startswith("Papers.LowTotalDegree."):
            require((FORMAL / modpath(module)).is_file(),
                    f"Vidick port depends on missing default source: {module}")
        if not module.startswith(("MIPRE.", "Vidick")) or module in seen:
            return
        require(module not in active, f"Cycle in Vidick port imports: {module}")
        active.add(module)
        source = root / modpath(module)
        require(source.is_file(), f"Vidick port input missing: {source}")
        for dep in IMPORT.findall(source.read_text()):
            visit(dep)
        active.remove(module)
        seen.add(module)
        ordered.append(module)

    for audit in audits:
        require(audit.is_file(), f"Vidick audit input missing: {audit}")
        for dep in IMPORT.findall(audit.read_text()):
            visit(dep)
    return ordered, audits


def relocate(module, source):
    if module in UNMODIFIED:
        return source
    lines = []
    for line in source.splitlines():
        if not re.match(r"^(?:(?:public|meta) )*import ", line):
            line = re.sub(r"\bTuring\b", "MIPRELegacyTuring", line)
            if module.endswith(".RelatesInSteps"):
                line = re.sub(r"\b(namespace|end) Relation\b", r"\1 MIPRELegacyRelation", line)
                if line == "namespace MIPRELegacyRelation":
                    line += "\nopen Relation"
            if re.match(r"^open .*\bRelation\b", line):
                line += " MIPRELegacyRelation"
        lines.append(line)
    text = "\n".join(lines) + "\n"
    if module in GETD:
        text = text.replace("@[expose] public section",
                            "import Mathlib.Data.List.GetD\n\n@[expose] public section", 1)
    if module == "MIPRE.Foundations.Games":
        text = text.replace("    mul_apply, transpose_apply]\n",
                            "    Matrix.mul_apply, Matrix.transpose_apply]\n")
    return text


def run(cmd, env, log, echo=False):
    cmd = [str(s) for s in cmd]
    print(f"+ {shlex.join(cmd)}  [log: {log}]", flush=True)
    with log.open("x") as dst:
        if echo:
            proc = subprocess.Popen(cmd, cwd=FORMAL, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            for line in proc.stdout:
                dst.write(line)
                dst.flush()
                print(line, end="", flush=True)
            code = proc.wait()
        else:
            code = subprocess.run(cmd, cwd=FORMAL, env=env, stdout=dst,
                                  stderr=subprocess.STDOUT).returncode
    require(code == 0, f"Command failed with status {code}. See {log}.")


def link_default_objects(lib, overlays):
    build_lib = FORMAL / ".lake" / "build" / "lib" / "lean"
    root = FORMAL / "Papers" / "LowTotalDegree"
    for source in root.rglob("*.lean"):
        relative = source.relative_to(FORMAL)
        if any(p.lower().startswith(("checkpoint", "draft")) for p in relative.parts[2:]):
            continue
        require(not (source.stem in overlays and source.parent == root),
                f"Overlay {source.name} now belongs to default Lake; update the replay plan.")
        dest = lib / relative
        dest.parent.mkdir(parents=True, exist_ok=True)
        require((build_lib / relative.with_suffix(".olean")).is_file(),
                f"Default Lake did not produce the source-owned object for {source}.")
        for artifact in (build_lib / relative.parent).glob(source.stem + ".*"):
            if artifact.is_file():
                (dest.parent / artifact.name).symlink_to(artifact)


def audit_axioms(lean, env, source, log, flags=()):
    run([lean, "-DwarningAsError=true", *flags, source], env, log)
    expected = len(re.findall(r"(?m)^\s*#print axioms\s", source.read_text()))
    result = log.read_text()
    lists = re.findall(r"depends on axioms:\s*\[([^]]*)\]", result)
    discharged = len(re.findall(r"does not depend on any axioms", result))
    require(expected > 0 and len(lists) + discharged == expected,
            f"Unexpected #print axioms output, see {log}")
    for axioms in lists:
        actual = {name.strip() for name in axioms.split(",") if name.strip()}
        require(actual <= AXIOM_WHITELIST,
                f"Disallowed overlay axiom, see {log}")


def replay_vidick(lean, env, lake_path, root, modules, audits, out):
    sources, objects = out / "vidick-src", out / "vidick-lib"
    logs = out / "vidick-logs"
    sources.mkdir()
    logs.mkdir()
    shutil.copyfile(root / "LICENSE", sources / "LICENSE")
    # No Cook–Levin library, original port .olean, or historical overlay is on this path.
    vidick_env = dict(env, LEAN_PATH=os.pathsep.join((str(objects), lake_path)))
    for module in modules:
        relative = modpath(module)
        source, obj = sources / relative, (objects / relative).with_suffix(".olean")
        source.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / relative, source)
        # PORT.md uses unmodified defaults for old MIPRE sources, and
        # autoImplicit=false for the nine project adapter sources.
        flags = () if module.startswith("MIPRE.") else ("-DautoImplicit=false",)
        log = logs / f"{module}.log"
        run([lean, f"--root={sources}", "-Dwarn.sorry=true", *flags, "-o", obj, source],
            vidick_env, log)
        require("declaration uses 'sorry'" not in log.read_text(),
                f"Sorry warning in the Vidick source replay; see {log}.")
    for original in audits:
        staged = sources / original.name
        shutil.copyfile(original, staged)
        audit_axioms(lean, vidick_env, staged, logs / f"{staged.stem}.log",
                     flags=("-DautoImplicit=false",))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="read-only preflight; do not build")
    parser.add_argument("--toolchain", type=Path, default=GOAL / "toolchain",
                        help="Lean distribution root (containing bin/lean and bin/lake)")
    parser.add_argument("--mipre", type=Path, default=GOAL / "upstream-mipre",
                        help=f"MIPRE source checkout or export at {MIPRE_COMMIT}")
    parser.add_argument("--vidick-port", type=Path, default=GOAL / "vidick-value-port",
                        help="separate checked Vidick value-approximation source port")
    parser.add_argument("--output", type=Path, help="new output directory (default: new sibling of formal)")
    args = parser.parse_args()
    tc, upstream = args.toolchain.resolve(), args.mipre.resolve()
    vidick_root = args.vidick_port.resolve()
    lean, lake, leanc = (tc / "bin" / name for name in ("lean", "lake", "leanc"))
    require(all(p.is_file() and os.access(p, os.X_OK) for p in (lean, lake, leanc)),
            f"Pinned binaries are not installed below {tc}/bin.")
    env = dict(os.environ, PATH=str(lean.parent) + os.pathsep + os.environ.get("PATH", os.defpath))
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env.setdefault("LEAN_NUM_THREADS", "1")
    env.setdefault("LAKE_CACHE_DIR", str(GOAL / "build-cache"))
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    require(re.search(r"\bversion 4\.36\.0,", version) and LEAN_COMMIT in version,
            f"Incorrect Lean toolchain: {version}")
    lake_v = subprocess.check_output([lake, "--version"], env=env, text=True).strip()
    require("Lean version 4.36.0)" in lake_v, f"Incorrect Lake toolchain: {lake_v}")
    require((FORMAL / "lean-toolchain").read_text().strip() == LEAN_VERSION,
            "Unexpected formal/lean-toolchain.")
    manifest = FORMAL / "lake-manifest.json"
    require(sha(manifest) == MANIFEST_SHA256, "Unexpected lake-manifest.json; use the release pins.")
    for pkg in json.loads(manifest.read_text())["packages"]:
        package = FORMAL / ".lake" / "packages" / pkg["name"].strip("«»")
        require(package.is_dir() and (package / pkg["configFile"]).is_file(),
                f"Install the pinned dependency and cache at {package} before replay.")
        if (package / ".git").exists():
            head = subprocess.check_output(["git", "-C", package, "rev-parse", "HEAD"],
                                           text=True).strip()
            require(head == pkg["rev"], f"Wrong dependency revision at {package}: {head}")
    for folder in (C102, C103):
        check_sums(folder, folder / "SHA256SUMS")
    checked = check_sums(upstream, HERE / "upstream-cook-levin.sha256")
    upstream_modules = upstream_plan(upstream)
    require(checked == {modpath(m) for m in upstream_modules}, "Pinned MIPRE closure changed.")
    vidick_modules, vidick_audits = vidick_plan(vidick_root)
    vidick_pins = check_sums(vidick_root, HERE / "vidick-value-port.sha256")
    vidick_required = ({modpath(m) for m in vidick_modules}
                       | {p.relative_to(vidick_root) for p in vidick_audits} | {Path("LICENSE")})
    require(vidick_pins == vidick_required, "Pinned Vidick port source closure changed.")
    overlay_sources = overlay_plan()
    audit_sources = [C101 / "TupleNativeLegacyRuntimeAxioms.lean",
                     C101 / "TupleNativePackedRuntimeAxioms.lean",
                     C102 / "TupleNativeSourceRuntimeC102Axioms.lean",
                     C103 / "TupleNativeCookLevinC103Axioms.lean",
                     HERE / "TupleNativeCookLevinC107Axioms.lean"]
    tracked = [manifest, *overlay_sources, *audit_sources,
               *(upstream / modpath(m) for m in upstream_modules),
               *(vidick_root / p for p in sorted(vidick_required))]
    initial = {p: sha(p) for p in tracked}
    print(version)
    print(lake_v)
    print(f"Manifest matches; pinned inputs: {len(upstream_modules)} MIPRE modules, "
          f"{len(overlay_sources)} Cook–Levin overlay modules, {len(audit_sources)} axiom files.")
    print(f"Isolated Vidick port: {len(vidick_modules)} source modules, "
          f"{len(vidick_audits)} axiom files.")
    if args.check:
        print("Read-only preflight passed. No build, replay, or audit was run.")
        return

    # Retain all artifacts; never clean the source or an earlier replay directory.
    have = shutil.disk_usage(FORMAL).free
    require(have >= 2 * (1 << 30), "Need at least 2 GiB free to start; a clean build needs more.")
    if args.output:
        out = args.output.resolve()
        require(not out.is_relative_to(FORMAL), "Output must be outside formal/.")
        out.mkdir(parents=True, exist_ok=False)
    else:
        out = Path(tempfile.mkdtemp(prefix="c107-replay-", dir=GOAL))
    print(f"Replay artifacts: {out}", flush=True)
    require(shutil.disk_usage(out).free >= 2 * (1 << 30),
            f"Need at least 2 GiB free on the replay output filesystem: {out}")
    (out / "input-sha256.txt").write_text("".join(f"{h}  {p}\n" for p, h in initial.items()))
    run([lake, "--no-cache", "--rehash", "--fail-fast", "build"], env,
        out / "default-lake.log", echo=True)
    run([lake, "--no-cache", "--fail-fast", "build",
         "+Mathlib.Computability.Language", "+Mathlib.Data.Sign.Defs",
         "+Mathlib.Analysis.CStarAlgebra.CStarMatrix"], env,
        out / "compatibility-mathlib.log", echo=True)
    lean_path = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"],
                                        cwd=FORMAL, env=env, text=True).strip()
    lib, relocated, overlay = out / "lib", out / "upstream-src", out / "overlay-src"
    link_default_objects(lib, {p.stem for p in overlay_sources})
    overlay_env = dict(env, LEAN_PATH=os.pathsep.join((str(lib), lean_path)))
    for module in upstream_modules:
        relative = modpath(module)
        source, obj = relocated / relative, (lib / relative).with_suffix(".olean")
        source.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(relocate(module, (upstream / relative).read_text()))
        flags = ["-DwarningAsError=" + ("true" if module in UNMODIFIED else "false")]
        run([lean, f"--root={relocated}", *flags, "-o", obj, source],
            overlay_env, out / f"upstream-{module}.log")
    for original in overlay_sources:
        relative = Path("Papers/LowTotalDegree") / original.name
        source, obj = overlay / relative, (lib / relative).with_suffix(".olean")
        source.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, source)
        run([lean, f"--root={overlay}", *STRICT, "-o", obj, source],
            overlay_env, out / f"{source.stem}.log")
    for audit in audit_sources:
        audit_axioms(lean, overlay_env, audit, out / f"{audit.stem}.log")

    replay_vidick(lean, env, lean_path, vidick_root, vidick_modules, vidick_audits, out)

    # Deliberately use the default Lake environment with no overlay paths.
    scanner_c, scanner = out / "audit-scanner.c", out / "audit-scanner"
    run([lean, "-c", scanner_c, "Verification/WholeProjectAxiomAudit.lean"],
        env, out / "audit-compile.log")
    run([leanc, "-O2", "-o", scanner, scanner_c], env, out / "audit-link.log")
    audit_log = out / "whole-project-audit.log"
    run([sys.executable, "Verification/whole_project_audit.py", "--lake", lake,
         "--scanner", scanner, "--manifest", out / "whole-project-inventory.tsv"],
        env, audit_log, echo=True)
    require("FULL PROJECT AXIOM AUDIT PASS" in audit_log.read_text(),
            "Whole-project inventory did not confirm full scope.")
    require(all(p.is_file() and sha(p) == h for p, h in initial.items()),
            "A pinned input changed during this replay. Do not use these results.")
    print(f"Default build, both isolated ports, and full default artifact audit passed: {out}")


if __name__ == "__main__":
    main()
