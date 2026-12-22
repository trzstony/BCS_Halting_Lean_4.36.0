#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export NATIVE_LEAN_OVERLAY="$out:$PWD/general-law"
for f in Input Quotient Fidelity Verified; do
  m=NativeWeightedConversion$f
  printf '\nReplaying %s\n' "$m"
  ./serial-strict.sh timeout 140s ./lean-joint.sh -M 6500 -o "$out/$m.olean" "$m.lean"
done
