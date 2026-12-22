#!/usr/bin/env bash
# Rebuild the final integration layer into an empty directory using the
# project's pinned prerequisite .oleans; the earlier sources can be
# replayed in local dependency order with replay_handoff.py.
set -euo pipefail
cd "$(dirname "$0")/native-code-producer"
producer="$PWD"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export NATIVE_LEAN_OVERLAY="$out:$producer/general-law"
printf 'Pinned toolchain: '
../toolchain/bin/lean --version
sha256sum ../Halting-LCS.tex ../prior/formal/lake-manifest.json
mods=(
  NativeStableRootCodeTransport
  NativeActualPacketCoreLaw
  NativeActualReadyKeys
  NativeActualRootModel
  NativeActualRootSelectedModel
  NativeActualRootSelectedProjections
  NativeActualPairedInputs
  NativeActualPairedCoordinates
  NativeActualPairedModels
  NativeActualPairedPacketPayload
  NativeActualPairedReady
  NativeCompleteCatalogueWidths
  NativeReadyFourierOccurrences
  NativeReadyFourierProjection
  NativeFourierOccurrenceTransport
  NativeActualPairedOccurrences
  NativeActualReadyProjectionData
  NativeActualPairedReadyProjection
  NativeActualPairedChartJoin
  NativeActualPairedProjectionJoin
  NativeActualAllRootEvidence
  NativeRuntimePresentationPositive
  NativeRuntimePresentationDefect
  NativeFinitePresentationAlphabet
  NativeFinitePresentationModel
  NativeRuntimeFinitePresentation
  NativeOccurrenceRationalLaw
  NativePresentationSupportComplexity
  NativeRuntimeFiniteLaw
  NativeWeightedPresentationEndpoint
  NativeHaltingLCSVerified
)
for m in "${mods[@]}"; do
  test ! -e "$out/$m.olean"
  printf '\nReplaying %s\n' "$m"
  ./serial-strict.sh timeout 150s ./lean-joint.sh -M 6400 -o "$out/$m.olean" "$m.lean"
done
printf '\nFinal statement and dependency audit\n'
./serial-strict.sh timeout 150s ./lean-joint.sh -M 6400 NativeHaltingLCSFinalAudit.lean | tee "$out/audit"
python - "$out/audit" <<'PYTHON'
import pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
targets = ("runtimeEvidence", "theorem_1_1", "weighted_presentation_verified")
for name in targets:
    m = re.search(r"'[^']*\." + name + r"' depends on axioms:\s*\[([^\]]*)\]", text)
    if m is None or {a.strip() for a in m.group(1).split(",")} != allowed:
        raise SystemExit(f"Audit failed: {name}")
print("FINAL_AUDIT_PASS: exact three standard axioms on all three endpoints.")
PYTHON
