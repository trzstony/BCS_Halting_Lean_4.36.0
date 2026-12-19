import os
import re
import subprocess
import sys
import shutil
from pathlib import Path

root = Path.cwd()
upstream = (root / "../repetition-port").resolve()
src = root / ".native_bridge_sources"
out = root / ".native_bridge_lib"
mods = [
    "MIPRE.Cslib.Foundations.Data.RelatesInSteps",
    "MIPRE.Cslib.Computability.Machines.Turing.MultiTape.Deterministic",
    "MIPRE.TM.MultiInput.Deterministic",
    "MIPRE.TM.MultiInput.Complexity",
    "MIPRE.TM.MultiInput.OneInputEquiv",
    "MIPRE.TM.Interp.Instr",
    "MIPRE.TM.Interp.Machine",
]
seen = set()
plan = []
def collect(mod):
    if mod in seen or not mod.startswith("MIPRE."):
        return
    seen.add(mod)
    name = Path(*mod.split(".")).with_suffix(".lean")
    orig = upstream / name
    for line in orig.read_text().splitlines():
        m = re.match(r"^(?:(?:public|meta) )*import\s+(MIPRE\S+)", line)
        if m:
            collect(m[1])
    plan.append(mod)
if len(sys.argv) > 1:
    for name in sys.argv[1:]:
        collect(name)
else:
    plan = mods
for mod in plan:
    if shutil.disk_usage(root).free < 300 * 2**20:
        sys.exit("Stopped before exceeding 300 MiB remaining disk")
    name = Path(*mod.split(".")).with_suffix(".lean")
    olean = (out / name).with_suffix(".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    (src / name).parent.mkdir(parents=True, exist_ok=True)
    orig = (upstream / name).read_text()
    lines = []
    for line in orig.splitlines():
        if not re.match(r"^(?:(?:public|meta) )*import ", line):
            line = re.sub(r"\bTuring\b", "MIPRELegacyTuring", line)
            if mod.endswith('.RelatesInSteps'):
                line = re.sub(r"\b(namespace|end) Relation\b", r"\1 MIPRELegacyRelation", line)
                if line == "namespace MIPRELegacyRelation":
                    line += "\nopen Relation"
            if re.match(r"^open .*\bRelation\b", line):
                line += " MIPRELegacyRelation"
        lines.append(line)
    new_source = "\n".join(lines) + "\n"
    if mod in {
        "MIPRE.TM.CookLevin.LayoutProg", "MIPRE.TM.CookLevin.Decoupled", "MIPRE.TM.CookLevin.Padded"
    }:
        new_source = new_source.replace(
            "@[expose] public section", "import Mathlib.Data.List.GetD\n\n@[expose] public section", 1)
    if mod == "MIPRE.Foundations.Games":
        # Port the exact trace expansion to protected Mathlib 4.36 names.
        new_source = new_source.replace(
          "    mul_apply, transpose_apply]\n",
          "    Matrix.mul_apply, Matrix.transpose_apply]\n")
    if olean.exists() and (src / name).exists() and (src / name).read_text() == new_source:
        continue
    if olean.exists() and not (src / name).exists():
        continue
    (src / name).write_text(new_source)
    print(mod, flush=True)
    logfile = root.parent / ("source-runtime-legacy-" + name.stem + "-c102.log")
    with logfile.open("w") as log:
        subprocess.run([str(root.parent / 'toolchain/bin/lean'), f"--root={src}",
                        "-DwarningAsError=false", "-o", str(olean), str(src / name)],
                       env=os.environ, stdout=log, stderr=subprocess.STDOUT, check=True)
