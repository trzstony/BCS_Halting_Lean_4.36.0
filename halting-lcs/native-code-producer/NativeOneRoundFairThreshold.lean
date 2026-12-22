import NativeOneRoundFairReverseCore
import NativeAdaptivePhysicalRE

set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript

open Matrix NativeSequentialUnitaryDensity NativeMIPFairGame

theorem fair_value_implies_physical_of_realizes (V : OneRound) (w : Input) (t : ℝ)
    (realizes : ∀ (S₀ : S (data V w)),
      ∃ d : ℕ, 0 < d ∧ ∃ U : Gates d, (∀ j, U j ∈ Matrix.unitaryGroup _ ℂ) ∧
        ∃ v : Basis (ofOneRound V) w d → ℂ, v ≠ 0 ∧
          physicalScore (ofOneRound V) w d U v = score (data V w) S₀)
    (ht : t < NativeMIPFairGame.value (data V w)) :
    physicalWinAbove (ofOneRound V) t w := by
  let _ : Nonempty (S (data V w)) :=
    MIPRE.ValueApprox.nonempty_tensorProductStrategy (base (data V w)).game
  obtain ⟨S₀,hS⟩ := (lt_ciSup_iff (score_bdd (data V w))).mp ht
  obtain ⟨d,hd,U,hU,v,hv,hscore⟩ := realizes S₀
  refine ⟨d,hd,U,hU,v,hv,?_⟩
  rw [hscore]
  exact hS

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.fair_value_implies_physical_of_realizes
