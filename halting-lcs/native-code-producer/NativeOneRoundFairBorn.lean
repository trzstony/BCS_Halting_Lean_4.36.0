import NativeOneRoundFairStrategy
import NativeOneRoundPhysicalBranch

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace HaltingLCS.NativeAdaptiveTranscript
open Matrix MIPRE NativeSequentialUnitaryDensity NativeMIPFairGame
open scoped BigOperators Kronecker

theorem physicalFairVector_energy (V : OneRound) (w : Input) (d : ℕ)
    (v : Basis (ofOneRound V) w d → ℂ) :
    energy (physicalFairVector V w d v) = energy v :=
  reindex_energy (finTwoArrowEquiv (Fin d)) v

theorem fairPhysical_born_explicit (V : OneRound) (w : Input) (d : ℕ) (U : Gates d)
    (hU : ∀ h, U h ∈ Matrix.unitaryGroup _ ℂ)
    (v : Basis (ofOneRound V) w d → ℂ) (hv : v ≠ 0)
    (i : seedType V w) (a b : Fin (nAnswer V w)) :
    let S₀ := fairStrategyOfPhysical V w d U hU v hv
    (star S₀.ψ ⬝ᵥ ((S₀.PA.M (aliceTag V w i) a ⊗ₖ
      S₀.PB.M (bobTag V w i) b) *ᵥ S₀.ψ)).re =
      (star (physicalFairVector V w d v) ⬝ᵥ
        ((((U (leftTag (V.alice (w,i.val))))ᴴ * answerProjector d _ (fairAnswerEquiv V w a) *
          U (leftTag (V.alice (w,i.val)))) ⊗ₖ
          ((U (rightTag (V.bob (w,i.val))))ᴴ * answerProjector d _ (fairAnswerEquiv V w b) *
          U (rightTag (V.bob (w,i.val))))) *ᵥ physicalFairVector V w d v)).re / energy v := by
  dsimp only [fairStrategyOfPhysical,fairPVM,unitaryPVM]
  rw [normalized_born _ _ (physicalFairVector_ne V w d v hv),
    physicalFairVector_energy,fairGate_alice,fairGate_bob]
  rfl

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.fairPhysical_born_explicit
