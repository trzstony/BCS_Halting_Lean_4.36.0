import NativeQuadraticAnalyticSelectedActualCornerErrorsComposition

set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open Matrix Finset Papers.LowTotalDegree.BCSHalting
open HaltingLCSCornerBoundary BaseRestrictionGap HaltingLCS.DetectingSupport

noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

theorem product_word_side (e : M) (he : e ≠ 0) (X Y Z : U n) :
    |cornerMult e X Y Z -
      atCorner e (((localComm X Y : U n) : M) - Z) ‖e‖| ≤
      2 * (boundary e ‖e‖ X + boundary e ‖e‖ Y) := by
  have hu : (((localComm X Y : U n) : M) - Z) * ((Y*X : U n) : M) =
      (((X*Y : U n) : M) - ((Z*Y*X : U n) : M)) := by
    rw [Matrix.sub_mul]
    congr 1
    · rw [← Submonoid.coe_mul]
      apply congrArg Subtype.val
      unfold localComm
      group
    · rw [← Submonoid.coe_mul]
      exact congrArg Subtype.val (mul_assoc Z Y X).symm
  have h := right_corner_change e (((localComm X Y : U n) : M) - Z)
    (norm_pos_iff.mpr he) (Y*X) 2 (diff_unitaries_left _ Z)
  rw [hu] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((boundary_mul e (norm_pos_iff.mpr he) Y X).trans_eq (add_comm _ _)) (by norm_num))

theorem comm_word_side (e : M) (he : e ≠ 0) (X Y : U n) :
    |cornerComm e X Y - atCorner e (((localComm X Y : U n) : M) - 1) ‖e‖| ≤
      2 * (boundary e ‖e‖ X + boundary e ‖e‖ Y) := by
  simpa only [cornerMult,cornerComm,OneMemClass.coe_one,one_mul] using product_word_side e he X Y 1

theorem product_word_side_sq (e : M) (he : e ≠ 0) (X Y Z : U n) (β : ℝ)
    (_hβ : 0 ≤ β) (hX : boundary e ‖e‖ X ≤ β) (hY : boundary e ‖e‖ Y ≤ β) :
    cornerMult e X Y Z ^ 2 ≤
      2 * atCorner e (((localComm X Y : U n) : M) - Z) ‖e‖ ^ 2 + 32*β^2 := by
  let d := atCorner e (((localComm X Y : U n) : M) - Z) ‖e‖
  have h := (abs_le.mp (product_word_side e he X Y Z)).2
  have hA : cornerMult e X Y Z ≤ d + 4*β := by linarith only [h,hX,hY]
  have hs := pow_le_pow_left₀ (show 0 ≤ cornerMult e X Y Z from by unfold cornerMult atCorner; positivity) hA 2
  change cornerMult e X Y Z ^ 2 ≤ 2*d^2 + 32*β^2
  nlinarith only [hs,sq_nonneg (d-4*β)]

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.product_word_side_sq
#print axioms HaltingLCS.QuadraticSelected.comm_word_side
