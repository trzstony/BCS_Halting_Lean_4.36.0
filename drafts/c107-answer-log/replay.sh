#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
goal=$(cd "$base/../.." && pwd)
cd "$goal/formal"
mkdir -p "$base/.checked/Papers"
# Lean 4.36 resolves each root namespace to one search entry. Merge the
# existing Papers objects by link without writing to the pinned build.
cp -asn "$PWD/.lake/build/lib/lean/Papers/." "$base/.checked/Papers/"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$base/.checked:$(printf '%s:' "$PWD"/.lake/packages/*/.lake/build/lib/lean)$PWD/.lake/build/lib/lean:$PWD/.native_bridge_lib:$PWD/.native_overlay_lib"
flags=(-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false
       -DmaxSynthPendingDepth=3 -Dweak.linter.flexible=true
       -Dweak.linter.mathlibStandardSet=true -Dweak.linter.sorryStatement=true
       -Dweak.linter.structurePropField=true -Dweak.linter.style.header=false
       -Dweak.linter.style.longFile=1500 -Dweak.linter.style.longFileDefValue=1500)
if [[ $# -eq 0 ]]; then
  set -- TupleNativeMIPRELogResources TupleNativeMIPRELogCircuit \
    TupleNativeMIPRELogProtocol TupleNativeMIPRELogBudget
fi
for module in "$@"; do
  path="Papers/LowTotalDegree/$module"
  mkdir -p "$base/.checked/$(dirname "$path")"
  for suffix in olean olean.private olean.server ir ir.sig; do
    if [[ -L "$base/.checked/$path.$suffix" ]]; then
      unlink "$base/.checked/$path.$suffix"
    fi
  done
  "$goal/toolchain/bin/lean" --root="$base" "${flags[@]}" -o "$base/.checked/$path.olean" "$base/$path.lean"
done
if [[ -f "$base/.checked/Papers/LowTotalDegree/TupleNativeMIPRELogBudget.olean" ]]; then
  "$goal/toolchain/bin/lean" --root="$base" "${flags[@]}" "$base/Verification/Axioms.lean"
fi
