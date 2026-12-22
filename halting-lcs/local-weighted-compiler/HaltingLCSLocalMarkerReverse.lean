import HaltingLCSLocalWeightedLayout

/-! The exact padded marker implies the sign flip in every group model
of the actually compiled separate marker system. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace HaltingLCS.LocalMarker

open Finset Papers.LowTotalDegree.BCSHalting
open BaseGame BaseSlofstraCompiler BaseSlofstraReverse

variable {G : Type} [Group G]

theorem markerRow_group_product (A : Model markerRows G) (r : Fin 4) :
    let T := markerTriple r
    A.val T.a * A.val T.b * A.val T.c = if r = 0 then A.J else 1 := by
  let T := markerTriple r
  let l := [T.a, T.b, T.c]
  have h := A.rowProduct r
  change l.toFinset.noncommProd A.val _ = _ at h
  rw [Finset.noncommProd_toFinset l _ _ (by simp [l, T.ab, T.ac, T.bc])] at h
  simpa [l, markerRows, mul_assoc] using h

theorem marker_core_sign_flip (A : Model markerRows G)
    (h : (markerConjugacy ()).Holds A.val) :
    A.val .t * A.val .j * (A.val .t)⁻¹ = A.val .j * A.J := by
  have h₀ : A.val .j * A.val .jp * A.val .z = A.J := by
    simpa [markerTriple] using markerRow_group_product A 0
  have h₁ : A.val .z * A.val .u * A.val .v = 1 := by
    simpa [markerTriple] using markerRow_group_product A 1
  have h₂ : A.val .u * A.val .w * A.val .x = 1 := by
    simpa [markerTriple] using markerRow_group_product A 2
  have h₃ : A.val .v * A.val .w * A.val .x = 1 := by
    simpa [markerTriple] using markerRow_group_product A 3
  have huv : A.val .u = A.val .v :=
    mul_right_cancel (mul_right_cancel (h₂.trans h₃.symm))
  have hz : A.val .z = 1 := by rwa [huv, mul_assoc, A.inv, mul_one] at h₁
  rw [hz, mul_one] at h₀
  have hjp : A.val .jp = A.val .j * A.J := by
    rw [← h₀, ← mul_assoc, A.inv, one_mul]
  change A.val .t * A.val .j * A.val .t = A.val .jp at h
  rw [inv_eq_of_mul_eq_one_right (A.inv .t), h, hjp]

theorem compiled_sign_flip (A : Model layout G) :
    A.val localT * A.val publicJ * (A.val localT)⁻¹ = A.val publicJ * A.J :=
  marker_core_sign_flip (restrictCompiled markerConjugacy A)
    (restrictCompiled_conjugacies markerConjugacy A ())

end HaltingLCS.LocalMarker
