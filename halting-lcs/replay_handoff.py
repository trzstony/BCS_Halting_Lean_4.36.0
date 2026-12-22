#!/usr/bin/env python3
"""Plan or replay project-local Lean modules after building the pinned Lake library.

Not an installer or full-project build. Without --run, print the resolved
source order. With --run, build that exact closure with strict warnings,
using the existing joint Lean wrapper and serial lock.
"""
import argparse
import os
import re
import subprocess
from pathlib import Path

TOP = Path(__file__).resolve().parent
PROD = TOP / "native-code-producer"
LOCAL = [TOP / p for p in (
    "native-code-producer/general-law", "native-code-producer",
    "native-local-templates", "local-word-gadget", "local-word-forward",
    "local-weighted-compiler", "compact-affine", "positive-halting",
    "center-walk", "spectral-roots", "elementary-extension", "auxiliary-gap",
    "weighted-schmidt", "explicit-compiler", "weighted-row-copy",
    "emitter-cost", "kernel-code", "native-weighted-law", "field-mask-cost",
    "palette-runtime", "literal-tests", "detecting-support", "local-window",
    "designated-corner", "machine-normalization", "trace-vector",
    "tracial-adapter", "weighted-bit",
)]
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.M)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("modules", nargs="+", help="Module names without .lean")
parser.add_argument("--run", action="store_true", help="Actually invoke Lean")
parser.add_argument("--force", action="store_true", help="Rebuild all resolved local targets")
parser.add_argument("--mem", default="6400", help="Lean memory bound in MB")
parser.add_argument("--time", default="150s", help="Individual replay cap for GNU timeout")
a = parser.parse_args()
seen = set()
stack = set()
order = []
external = set()

def visit(name):
    if name in seen:
        return
    if name in stack:
        raise SystemExit(f"Local import cycle: {name}")
    rel = Path(*name.split(".")).with_suffix(".lean")
    choices = [d / rel for d in LOCAL if (d / rel).is_file()]
    if not choices:
        external.add(name)
        seen.add(name)
        return
    src = choices[0]
    stack.add(name)
    # Import commands are normally one per line in this project.
    for dep in IMPORT.findall(src.read_text()):
        visit(dep)
    stack.remove(name)
    seen.add(name)
    order.append((name, src, len(choices)))

for name in a.modules:
    visit(name)
for name, src, count in order:
    print(f"{name}: {src.relative_to(TOP)}" + (f" [selected first of {count}]" if count > 1 else ""))
if external:
    print(f"Prebuilt/external imports not replayed by this script ({len(external)}):")
    print(" ".join(sorted(external)))

if a.run:
    env = os.environ.copy()
    env["NATIVE_LEAN_OVERLAY"] = str(PROD / "general-law")
    if not (TOP / "toolchain/bin/lean").exists():
        raise SystemExit("Set up the pinned toolchain link as described in HANDOFF.md.")
    rebuilt = False
    for name, src, _ in order:
        target = src.with_suffix(".olean")
        if not (a.force or rebuilt or not target.exists() or target.stat().st_mtime < src.stat().st_mtime):
            continue
        print(f"Replaying {name}", flush=True)
        subprocess.run(
            [str(PROD / "serial-strict.sh"), "timeout", a.time,
             str(PROD / "lean-joint.sh"), "-M", a.mem, f"--root={src.parent}",
             "-o", str(target), str(src)],
            cwd=PROD, env=env, check=True,
        )
        rebuilt = True
