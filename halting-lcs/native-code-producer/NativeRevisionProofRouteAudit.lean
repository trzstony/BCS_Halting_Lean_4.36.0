import NativeRevisionQuadraticMIPComplete
import NativeRevisionCoreProofRouteAudit
import NativeProofRouteAuditCore

/-! Audit actual kernel constant dependencies instead of inferring
the proof route from import names. Earlier verified files may be
imported for generic lemmas, but their old main theorems are not used
to prove the new degree-two endpoints. -/
open HaltingLCS.ProofRouteAudit
set_option maxHeartbeats 0

run_cmd do
  audit `HaltingLCS.NativeAdaptiveTranscript.quadratic_mipStar_eq_RE
    [ `HaltingLCS.NativeRevisionQuadraticMIP.re_subset_mipStarOneRound,
      `HaltingLCS.NativeRevisionUnamplified.unamplifiedCompiler_correct,
      `HaltingLCS.NativeQuadraticEndToEndEvidence.evidence,
      `HaltingLCS.NativeAdaptiveTranscript.ordinaryMIPStar_subset_RE,
      `HaltingLCS.NativeAdaptiveTranscript.oneRound_value_iff_physical ]
    [ `HaltingLCS.NativeHaltingLCSSpecification.theorem_1_1,
      `HaltingLCS.NativeHaltingLCSSpecification.Packed.re_subset_mipStarOneRound,
      `HaltingLCS.NativeActualAllRootEvidence.runtimeEvidence,
      `HaltingLCS.NativeAdaptiveTranscript.mipStar_eq_RE,
      `HaltingGameValue.HaltingReducesToGameValue ]

run_cmd do
  audit `HaltingLCS.NativeRevisionQuadraticMIP.cor_mip_short_protocol
    [ `HaltingLCS.NativeRevisionUnamplified.unamplifiedCompiler_correct,
      `HaltingLCS.NativeRevisionUnamplified.unamplifiedCompiler_polytime,
      `HaltingLCS.NativeQuadraticEndToEndEvidence.evidence ]
    [ `HaltingLCS.NativeHaltingLCSSpecification.Packed.unamplifiedCompiler_correct,
      `HaltingLCS.NativeActualAllRootEvidence.runtimeEvidence,
      `HaltingGameValue.HaltingReducesToGameValue ]


#print axioms HaltingLCS.NativeRevisionQuadraticFinal.theorem_1_revised
#print axioms HaltingLCS.NativeAdaptiveTranscript.quadratic_mipStar_eq_RE

#print axioms HaltingLCS.NativeRevisionQuadraticMIP.cor_mip_short_protocol
