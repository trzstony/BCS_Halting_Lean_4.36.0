#!/usr/bin/env bash
# Rebuild the standalone wrapper against the pinned, already-built project libraries.
set -euo pipefail
cd "$(dirname "$0")"
build="$(mktemp -d "$PWD/.cvy-standalone.XXXXXXXX")"
trap 'rm -rf "$build"' EXIT
export NATIVE_LEAN_OVERLAY="$build:${NATIVE_LEAN_OVERLAY:-$PWD/nonhyperlinear-overlay:$PWD/general-law}"
for m in   NativeStandaloneCVY   NativeStandaloneCVYQuantum   NativeStandaloneCVYColumns   NativeStandaloneCVYRecovery   NativeStandaloneCVYHonest   NativeStandaloneCVYResources   NativeStandaloneCVYCounts   NativeStandaloneCVYPerfect; do
  ./lean-joint.sh -M "${LEAN_MEMORY_MB:-6700}" -o "$build/$m.olean" "$m.lean"
done
./lean-joint.sh -M "${LEAN_MEMORY_MB:-6700}" AuditNativeStandaloneCVY.lean
