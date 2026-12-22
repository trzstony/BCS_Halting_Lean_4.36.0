#!/usr/bin/env bash
# Run after the pinned dependency build and original final endpoint replay.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export NATIVE_LEAN_OVERLAY="$out:$PWD/general-law"
../toolchain/bin/lean --version
for m in NativeFixedInterpreterBridge NativeTableInterpreterCodec NativeTableSerializationPrimrec NativeTableInterpreterProgram NativeExplicitTableHalting NativeExplicitTablePresentation; do
  printf '\nReplaying %s\n' "$m"
  ./serial-strict.sh timeout 160s ./lean-joint.sh -o "$out/$m.olean" "$m.lean"
done
