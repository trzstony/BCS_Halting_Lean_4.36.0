#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
producer="$PWD"
root="$(dirname "$producer")"
mkdir -p nonhyperlinear-overlay
python - "$producer/nonhyperlinear-overlay" "$root/checked-modules" "$root/literal-tests/.joint-library" "$producer/general-law" "$root/prior/formal/.lake/build/lib/lean" <<'PY'
from pathlib import Path
import sys
out,*roots = map(Path,sys.argv[1:])
for source in roots:
  for f in (source/'Papers').rglob('*'):
    if f.is_file() and ('.olean' in f.name or f.suffix == '.ir'):
      o = out / f.relative_to(source)
      o.parent.mkdir(parents=True,exist_ok=True)
      if not o.exists():
        o.symlink_to(f)
PY
cd "$root"
python native-code-producer/prepare_nonhyperlinear_mathlib.py
python native-code-producer/prepare_nonhyperlinear_cslib.py
python native-code-producer/prepare_nonhyperlinear_papers.py
cd "$producer"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export NATIVE_LEAN_OVERLAY="$out:$producer/nonhyperlinear-overlay:$producer/general-law"
for m in NativeHaltingLCSDiagonal NativeHaltingLCSGroupWire NativeHaltingLCSGroupModel \
  NativeHaltingLCSComputability NativeHaltingLCSNonhyperlinearCore NativeGroupGameSupport \
  NativeGroupCommuting NativeGroupSV NativeHaltingLCSNonhyperlinear; do
  echo "Replay $m"
  ./lean-joint.sh -o "$out/$m.olean" "$m.lean"
done
