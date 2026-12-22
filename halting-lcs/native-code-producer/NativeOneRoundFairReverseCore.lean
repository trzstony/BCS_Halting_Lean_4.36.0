import NativeOneRoundFairReverseBorn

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
theorem realizes_fair_of_sum (V : OneRound) (w : Input) (S₀ : S (data V w))
    (hfair : score (data V w) S₀ =
      (∑ s : seedType V w, ∑ i : Fin (nAnswer V w), ∑ j : Fin (nAnswer V w),
        if V.accept ((w,s.val),(i.val,j.val)) then
          (star S₀.ψ ⬝ᵥ ((S₀.PA.M (aliceTag V w s) i ⊗ₖ
            S₀.PB.M (bobTag V w s) j) *ᵥ S₀.ψ)).re else 0) / seedCount V w) :
    ∃ d : ℕ, 0 < d ∧ ∃ U : Gates d, (∀ j, U j ∈ Matrix.unitaryGroup _ ℂ) ∧
      ∃ v : Basis (ofOneRound V) w d → ℂ, v ≠ 0 ∧
        physicalScore (ofOneRound V) w d U v = score (data V w) S₀ := by
  classical
  obtain ⟨d,hd,U,hU,v,hvn,hv,hBorn⟩ := realizes_fair_born V w S₀
  let ea : Fin (AnswerCount V w) ≃ Fin (nAnswer V w) := finCongr (nAnswer_eq V w).symm
  have hea (b : Fin (AnswerCount V w)) : (ea b : ℕ) = b.val := rfl
  refine ⟨d,hd,U,hU,v,hvn,?_⟩
  rw [oneRound_physicalScore_eq_born,hfair,hv,mul_one]
  apply congrArg (fun r : ℝ => r / (seedCount V w : ℝ))
  apply Finset.sum_congr rfl
  intro s _
  refine Fintype.sum_equiv ea _ _ (fun i => ?_)
  refine Fintype.sum_equiv ea _ _ (fun j => ?_)
  simp only [hea]
  by_cases h : V.accept ((w,s.val),(i.val,j.val)) = true
  · simp only [h,ite_true]
    exact hBorn s i j
  · simp [h]

end
end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.realizes_fair_of_sum
