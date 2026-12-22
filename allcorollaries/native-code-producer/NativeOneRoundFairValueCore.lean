import NativeOneRoundFairBorn
import NativeOneRoundPhysicalScore
import NativeAdaptivePhysicalRE

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace HaltingLCS.NativeAdaptiveTranscript
open Matrix MIPRE NativeSequentialUnitaryDensity NativeMIPFairGame
open scoped BigOperators Kronecker

theorem fairPhysical_born (V : OneRound) (w : Input) (d : ℕ) (U : Gates d)
    (hU : ∀ h, U h ∈ Matrix.unitaryGroup _ ℂ)
    (v : Basis (ofOneRound V) w d → ℂ) (hv : v ≠ 0)
    (i : seedType V w) (a b : Fin (nAnswer V w)) :
    let S₀ := fairStrategyOfPhysical V w d U hU v hv
    (star S₀.ψ ⬝ᵥ ((S₀.PA.M (aliceTag V w i) a ⊗ₖ
      S₀.PB.M (bobTag V w i) b) *ᵥ S₀.ψ)).re =
      bornTerm V w d U v (V.alice (w,i.val)) (V.bob (w,i.val))
        (fairAnswerEquiv V w a) (fairAnswerEquiv V w b) / energy v := by
  exact fairPhysical_born_explicit V w d U hU v hv i a b

/-- A legal adaptive unitary strategy for the two-question scheduler yields
a single fair-bit one-round strategy of exactly the same score. -/
theorem physical_to_fair_score_of_sum (V : OneRound) (w : Input) (d : ℕ) (U : Gates d)
    (hU : ∀ h, U h ∈ Matrix.unitaryGroup _ ℂ)
    (v : Basis (ofOneRound V) w d → ℂ) (hv : v ≠ 0)
    (hFair : score (data V w) (fairStrategyOfPhysical V w d U hU v hv) =
      (∑ i : seedType V w, ∑ a : Fin (nAnswer V w), ∑ b : Fin (nAnswer V w),
        if V.accept ((w,i.val),(a.val,b.val)) then
          (star (fairStrategyOfPhysical V w d U hU v hv).ψ ⬝ᵥ
            (((fairStrategyOfPhysical V w d U hU v hv).PA.M (aliceTag V w i) a ⊗ₖ
              (fairStrategyOfPhysical V w d U hU v hv).PB.M (bobTag V w i) b) *ᵥ
              (fairStrategyOfPhysical V w d U hU v hv).ψ)).re else 0) / seedCount V w) :
    score (data V w) (fairStrategyOfPhysical V w d U hU v hv) =
      physicalScore (ofOneRound V) w d U v := by
  rw [hFair,oneRound_physicalScore_eq_born]
  have hsum :
      (∑ i : seedType V w, ∑ a : Fin (nAnswer V w), ∑ b : Fin (nAnswer V w),
        if V.accept ((w,i.val),(a.val,b.val)) then
          (star (fairStrategyOfPhysical V w d U hU v hv).ψ ⬝ᵥ
            (((fairStrategyOfPhysical V w d U hU v hv).PA.M (aliceTag V w i) a ⊗ₖ
              (fairStrategyOfPhysical V w d U hU v hv).PB.M (bobTag V w i) b) *ᵥ
              (fairStrategyOfPhysical V w d U hU v hv).ψ)).re else 0) =
      (∑ i : seedType V w, ∑ a : Fin (AnswerCount V w), ∑ b : Fin (AnswerCount V w),
        if V.accept ((w,i.val),(a.val,b.val)) then
          bornTerm V w d U v (V.alice (w,i.val)) (V.bob (w,i.val)) a b else 0) / energy v := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    refine Fintype.sum_equiv (fairAnswerEquiv V w) _ _ (fun a => ?_)
    refine Fintype.sum_equiv (fairAnswerEquiv V w) _ _ (fun b => ?_)
    rw [fairAnswerEquiv_val,fairAnswerEquiv_val]
    by_cases h : V.accept ((w,i.val),(a.val,b.val)) = true
    · simp only [h,ite_true]
      simpa only [div_eq_mul_inv] using fairPhysical_born V w d U hU v hv i a b
    · simp [h]
  rw [hsum,div_div,mul_comm (energy v)]
  rfl

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.physical_to_fair_score_of_sum
