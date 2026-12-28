import NativeOrdinaryMIPClass
import NativeAdaptiveMIPClassJoin
import NativeRevisionQuadraticMIP
import NativeOneRoundAdaptiveValue

/-! Integration of the ordinary adaptive and fixed-gap one-round MIP* classes. -/

set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript

/-- The standard fixed-gap adaptive verifier class is exactly RE.
The lower inclusion uses the actual short-answer Halting-LCS construction
and a fixed number of parallel repetitions; the upper is effective
strict-threshold recognition for arbitrary finite-dimensional instruments. -/
theorem quadratic_mipStar_eq_RE (P : Input → Prop) : OrdinaryMIPStar P ↔ REPred P := by
  constructor
  · exact ordinaryMIPStar_subset_RE
  · intro hp
    have hlo := NativeRevisionQuadraticMIP.re_subset_mipStarOneRound hp
    exact ordinaryMIPStar_iff_physical.mpr
      (oneRound_to_adaptive_of_score_iff oneRound_value_iff_physical hlo)

theorem quadratic_oneRound_mipStar_eq_RE (P : Input → Prop) : NativeMIPFairGame.MIPStarOneRound P ↔ REPred P := by
  constructor
  · intro hp
    exact mipStar_subset_RE (oneRound_to_adaptive_of_score_iff oneRound_value_iff_physical hp)
  · exact NativeRevisionQuadraticMIP.re_subset_mipStarOneRound

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.quadratic_mipStar_eq_RE
#print axioms HaltingLCS.NativeAdaptiveTranscript.quadratic_oneRound_mipStar_eq_RE
