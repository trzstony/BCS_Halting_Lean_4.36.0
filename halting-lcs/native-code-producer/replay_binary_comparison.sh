#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export NATIVE_LEAN_OVERLAY="$out:$PWD/nonhyperlinear-overlay:$PWD/general-law"
for m in NativeBinaryComparisonUnpadded NativeBinaryComparisonPerfect NativeBinaryComparisonTickets NativeBinaryComparisonProposition; do
  echo "Replay $m"
  ./serial-strict.sh timeout 240s ./lean-joint.sh -o "$out/$m.olean" "$m.lean"
done
