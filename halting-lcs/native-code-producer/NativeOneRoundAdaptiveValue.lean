import NativeOneRoundFairReverse
import NativeOneRoundFairValueForward

set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript

/-- The exact fair-coin finite-dimensional one-round value and the
operational two-message verifier agree at every strict threshold. -/
theorem oneRound_value_iff_physical (V : OneRound) (w : Input) (t : ℝ) :
    t < NativeMIPFairGame.value (NativeMIPFairGame.data V w) ↔
      physicalWinAbove (ofOneRound V) t w :=
  ⟨fair_value_implies_physical V w t, physicalWinAbove_to_oneRound_value V w t⟩

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.oneRound_value_iff_physical
