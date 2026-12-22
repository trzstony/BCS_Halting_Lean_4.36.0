#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
producer="$PWD"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export NATIVE_LEAN_OVERLAY="$out:$producer/general-law"
for m in NativeGridEnumeration NativeGridProgram NativeGridEffective NativeGridPostfix \
  NativeGridRightPostfix NativeGridComplexPostfix NativeGridNumericResidual \
  NativeGridNumericFactors NativeGridNumericGameDefs NativeGridBoardIndex \
  NativeGridNumericCorrespondence NativeGridNumericGame NativeGridLiteralProgram; do
  echo "Replay $m"
  ./lean-joint.sh -o "$out/$m.olean" "$m.lean"
done
./lean-joint.sh AuditNativeGridNumeric.lean
