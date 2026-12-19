#!/usr/bin/env bash
set -e
export PATH="$PWD/../toolchain/bin:$PATH" LAKE_CACHE_DIR="$PWD/../build-cache" LEAN_NUM_THREADS=1
export LEAN_PATH="$(printf '%s:' "$PWD"/.lake/packages/*/.lake/build/lib/lean)$PWD/.lake/build/lib/lean:$PWD/.native_bridge_lib"
m=$1
lean --root=.native_overlay -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 -Dweak.linter.flexible=true -Dweak.linter.mathlibStandardSet=true \
  -Dweak.linter.sorryStatement=true -Dweak.linter.structurePropField=true \
  -Dweak.linter.style.header=false -Dweak.linter.style.longFile=1500 \
  -Dweak.linter.style.longFileDefValue=1500 \
  -o ".lake/build/lib/lean/Papers/LowTotalDegree/TupleNative${m}.olean" \
  ".native_overlay/Papers/LowTotalDegree/TupleNative${m}.lean" \
  > "../source-runtime-TupleNative${m}-c${2:-102}-direct.log" 2>&1
