import NativeOneRoundFairSingle

set_option autoImplicit false
set_option maxHeartbeats 145000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeMIPFairGame
open Matrix MIPRE NativeMIPVerifierCode
open scoped BigOperators Kronecker
noncomputable section

theorem fair_score_sum (V : Verifier) (w : Input) (S₀ : S (data V w)) :
    score (data V w) S₀ =
      (∑ i : seedType V w, ∑ a : Fin (nAnswer V w), ∑ b : Fin (nAnswer V w),
        if V.accept ((w,i.val),(a.val,b.val)) then
          (star S₀.ψ ⬝ᵥ ((S₀.PA.M (aliceTag V w i) a ⊗ₖ
            S₀.PB.M (bobTag V w i) b) *ᵥ S₀.ψ)).re else 0) / seedCount V w := by
  have h : seeds (data V w) = List.ofFn (fun i : seedType V w => branch V (w,i.val)) := by
    apply List.ext_getElem
    · simp [seeds,data]
    · intro i hi hj
      simp [seeds,data]
  rw [score,h,List.map_ofFn,List.sum_ofFn,List.length_ofFn]
  apply congrArg (fun r : ℝ => r / (seedCount V w : ℝ))
  apply Finset.sum_congr rfl
  intro i _
  exact value_one_seed V w i S₀

end
end HaltingLCS.NativeMIPFairGame
#print axioms HaltingLCS.NativeMIPFairGame.fair_score_sum
