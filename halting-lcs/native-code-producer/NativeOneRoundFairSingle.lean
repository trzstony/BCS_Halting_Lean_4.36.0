import NativeOneRoundFairPoint
import NativeOneRoundFairFormula

set_option autoImplicit false
set_option maxHeartbeats 145000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeMIPFairGame
open Matrix MIPRE NativeMIPVerifierCode
open scoped BigOperators Kronecker
noncomputable section

theorem value_one_seed (V : Verifier) (w : Input) (i : seedType V w) (S₀ : S (data V w)) :
    (onGame (data V w) (branch V (w,i.val)) S₀).value =
      ∑ a : Fin (nAnswer V w), ∑ b : Fin (nAnswer V w),
        if V.accept ((w,i.val),(a.val,b.val)) then
          (star S₀.ψ ⬝ᵥ ((S₀.PA.M (aliceTag V w i) a ⊗ₖ
            S₀.PB.M (bobTag V w i) b) *ᵥ S₀.ψ)).re else 0 :=
  branch_score (data V w) (branch V (w,i.val)) S₀ (aliceTag V w i) (bobTag V w i)
    (fun a b => V.accept ((w,i.val),(a.val,b.val))) (point_mass V w i) (point_accept V w i)


end
end HaltingLCS.NativeMIPFairGame
