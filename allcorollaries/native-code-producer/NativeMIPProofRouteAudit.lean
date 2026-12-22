import NativeHaltingLCSMIPComplete
import NativeCorollaryShortProtocol
import NativeProofRouteAuditCore

open HaltingLCS.ProofRouteAudit
set_option maxHeartbeats 0

run_cmd do
  audit `HaltingLCS.NativeAdaptiveTranscript.mipStar_eq_RE
    [ `HaltingLCS.NativeHaltingLCSSpecification.Packed.re_subset_mipStarOneRound,
      `HaltingLCS.NativeAdaptiveTranscript.oneRound_value_iff_physical,
      `HaltingLCS.NativeAdaptiveTranscript.ordinaryMIPStar_subset_RE,
      `HaltingLCS.NativeHaltingLCSSpecification.Packed.ExactAlphabet.unamplifiedCompiler_correct,
      `HaltingLCS.NativeHaltingLCSSpecification.Packed.fixed_half_repetition_for_short_games,
      `HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch.concreteMatch,
      `HaltingLCS.NativeMIPRepeatedCodec.Match.value_eq,
      `HaltingLCS.NativeFreshRegister.instrumentWinAbove_iff_physical,
      `HaltingLCS.NativeAdaptiveTranscript.physicalWinAbove_re,
      `HaltingLCS.NativeSequentialRawPath.exists_check_iff,
      `HaltingLCS.NativeActualAllRootEvidence.runtimeEvidence ]
    [ `HaltingGameValue.HaltingReducesToGameValue ]

run_cmd do
  audit `HaltingLCS.NativeHaltingLCSSpecification.Packed.cor_mip_short_protocol
    [ `HaltingLCS.NativeHaltingLCSSpecification.Packed.unamplifiedCompiler_fair,
      `HaltingLCS.NativeHaltingLCSSpecification.Packed.unamplifiedCompiler_correct,
      `HaltingLCS.NativeHaltingLCSSpecification.Packed.unamplifiedCompiler_polytime,
      `HaltingLCS.NativeActualAllRootEvidence.runtimeEvidence ]
    [ `HaltingGameValue.HaltingReducesToGameValue ]
