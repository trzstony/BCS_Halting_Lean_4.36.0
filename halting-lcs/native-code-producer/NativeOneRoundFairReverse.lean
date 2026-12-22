import NativeOneRoundFairReverseCore
import NativeOneRoundFairSum
import NativeOneRoundFairThreshold

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace HaltingLCS.NativeAdaptiveTranscript

open Matrix NativeSequentialUnitaryDensity NativeMIPFairGame
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

noncomputable section

/-- Every simultaneous finite-dimensional strategy has a common-dimensional
physical realization by history-local unitaries and modulo readout. -/
theorem realizes_fair (V : OneRound) (w : Input) (S₀ : S (data V w)) :
    ∃ d : ℕ, 0 < d ∧ ∃ U : Gates d, (∀ j, U j ∈ Matrix.unitaryGroup _ ℂ) ∧
      ∃ v : Basis (ofOneRound V) w d → ℂ, v ≠ 0 ∧
        physicalScore (ofOneRound V) w d U v = score (data V w) S₀ := realizes_fair_of_sum V w S₀ (fair_score_sum V w S₀)

theorem fair_value_implies_physical (V : OneRound) (w : Input) (t : ℝ)
    (ht : t < NativeMIPFairGame.value (data V w)) :
    physicalWinAbove (ofOneRound V) t w :=
  fair_value_implies_physical_of_realizes V w t (realizes_fair V w) ht

end
end HaltingLCS.NativeAdaptiveTranscript

#print axioms HaltingLCS.NativeAdaptiveTranscript.realizes_fair
#print axioms HaltingLCS.NativeAdaptiveTranscript.fair_value_implies_physical
