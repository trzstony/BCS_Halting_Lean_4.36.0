import NativeOneRoundFairTags
import NativeMIPFairBranch
import NativeMIPVerifierTable
import NativeMIPFairScoreBridge

set_option autoImplicit false
set_option maxHeartbeats 145000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeMIPFairGame
open Matrix MIPRE NativeMIPVerifierCode
open scoped BigOperators Kronecker
noncomputable section

theorem point_mass (V : Verifier) (w : Input) (i : seedType V w)
    (u v : Fin (nQuestion V w)) :
    (branchGameData (data V w) (branch V (w,i.val))).game.μ u v =
      if u = aliceTag V w i ∧ v = bobTag V w i then 1 else 0 := by
  rw [branch_mu _ _ (branch_valid V w i.val i.isLt)]
  apply if_congr
  · exact ⟨fun h => ⟨Fin.ext h.1, Fin.ext h.2⟩,
      fun h => ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩⟩
  · rfl
  · rfl

theorem point_accept (V : Verifier) (w : Input) (i : seedType V w)
    (a b : Fin (nAnswer V w)) :
    (branchGameData (data V w) (branch V (w,i.val))).game.D
      (aliceTag V w i) (bobTag V w i) a b = V.accept ((w,i.val),(a.val,b.val)) := by
  have ha : a.val < answerCount V w := (nAnswer_eq V w) ▸ a.isLt
  have hb : b.val < answerCount V w := (nAnswer_eq V w) ▸ b.isLt
  calc
    _ = decide ((a.val,b.val) ∈ accepted V (w,i.val)) := branch_D _ _ _ _ _ _ rfl rfl
    _ = _ := Bool.eq_iff_iff.mpr ((Iff.of_eq decide_eq_true_eq).trans (accepted_mem_iff V (w,i.val) a.val b.val ha hb))


end
end HaltingLCS.NativeMIPFairGame
