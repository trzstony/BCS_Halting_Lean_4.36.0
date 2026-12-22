import NativeOneRoundFairValueCore
import NativeOneRoundFairSum

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace HaltingLCS.NativeAdaptiveTranscript
open Matrix MIPRE NativeSequentialUnitaryDensity NativeMIPFairGame
open scoped BigOperators Kronecker

theorem physical_to_fair_score (V : OneRound) (w : Input) (d : ℕ) (U : Gates d)
    (hU : ∀ h, U h ∈ Matrix.unitaryGroup _ ℂ)
    (v : Basis (ofOneRound V) w d → ℂ) (hv : v ≠ 0) :
    score (data V w) (fairStrategyOfPhysical V w d U hU v hv) =
      physicalScore (ofOneRound V) w d U v :=
  physical_to_fair_score_of_sum V w d U hU v hv (fair_score_sum V w _)

theorem physicalWinAbove_to_oneRound_value (V : OneRound) (w : Input) (t : ℝ) :
    physicalWinAbove (ofOneRound V) t w → t < value (data V w) := by
  rintro ⟨d,hd,U,hU,v,hv,ht⟩
  rw [← physical_to_fair_score V w d U hU v hv] at ht
  exact ht.trans_le (le_ciSup (score_bdd _) _)

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.physicalWinAbove_to_oneRound_value
