module

public import Papers.LowTotalDegree.BCSHalting.CornerExpectationCoordinates
import Mathlib.Tactic

/-! Transport between literal rank coordinates of two corresponding
corners. The inverse-coordinate lifts intertwine the actual ambient
change of basis, not just a dimension comparison. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CornerCoordinateTransport

open Matrix CornerBasisTransfer CornerCoordinateMatrix CornerExpectationCoordinates
open CornerCoefficientTestLift CornerTraceScaling

variable {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
variable {Q : Matrix m m ℂ} {P : Matrix k k ℂ}
variable (B : CornerCoordinates Q) (D : CornerCoordinates P)

abbrev Space {m : Type} [Fintype m] [DecidableEq m] {Q : Matrix m m ℂ}
    (B : CornerCoordinates Q) :=
  Matrix (Fin (rank B)) (Fin (rank B)) ℂ

omit [Fintype k] [DecidableEq k] in
theorem up_mul (X Y : Space B) : up B (X * Y) = up B X * up B Y := by
  simp only [up_apply, inflate_mul, map_mul]

omit [Fintype k] [DecidableEq k] in
theorem up_star (X : Space B) : up B (star X) = star (up B X) := by
  change up B Xᴴ = (up B X)ᴴ
  rw [up_apply, up_apply, inflate_adjoint, ← star_eq_conjTranspose, map_star,
    star_eq_conjTranspose]

omit [Fintype k] [DecidableEq k] in
theorem up_one : up B (1 : Space B) = Q := by
  rw [up_apply, inflate_one, ← action_coord B, StarAlgEquiv.symm_apply_apply]

variable (T : Matrix m m ℂ ≃⋆ₐ[ℂ] Matrix k k ℂ)
variable (hT : T Q = P)

include hT in
omit [DecidableEq m] [DecidableEq k] in
theorem map_support {X : Matrix m m ℂ} (hl : Q * X = X) (hr : X * Q = X) :
    P * T X = T X ∧ T X * P = T X := by
  constructor
  · rw [← hT, ← map_mul, hl]
  · rw [← hT, ← map_mul, hr]

def coordsMap (X : Space B) : Space D :=
  down D (T (up B X))

include hT in
theorem coordsMap_up (X : Space B) : up D (coordsMap B D T X) = T (up B X) := by
  obtain ⟨hl, hr⟩ := map_support T hT (up_support B X).1 (up_support B X).2
  exact up_down D _ hl hr

set_option maxHeartbeats 750000 in
-- Both corners use their own given coordinate systems.
def transport : Space B ≃⋆ₐ[ℂ] Space D where
  toFun := coordsMap B D T
  invFun := coordsMap D B T.symm
  left_inv X := by
    change down B (T.symm (up D (coordsMap B D T X))) = X
    rw [coordsMap_up B D T hT, StarAlgEquiv.symm_apply_apply, down_apply, coords_up]
  right_inv X := by
    change down D (T (up B (coordsMap D B T.symm X))) = X
    have hT' : T.symm P = Q := by rw [← hT, StarAlgEquiv.symm_apply_apply]
    rw [coordsMap_up D B T.symm hT', StarAlgEquiv.apply_symm_apply, down_apply, coords_up]
  map_mul' X Y := by
    unfold coordsMap
    rw [up_mul, map_mul, down_mul D _ _ (map_support T hT (up_support B X).1 (up_support B X).2).2]
  map_add' X Y := by
    simp only [coordsMap, map_add]
  map_star' X := by
    change down D (T (up B (star X))) = star (down D (T (up B X)))
    rw [up_star, map_star, star_eq_conjTranspose, down_star, star_eq_conjTranspose]
  map_smul' c X := by
    simp only [coordsMap, map_smul]

theorem transport_apply (X : Space B) : transport B D T hT X = down D (T (up B X)) := rfl

theorem transport_up (X : Space B) : up D (transport B D T hT X) = T (up B X) :=
  coordsMap_up B D T hT X

end Papers.LowTotalDegree.BCSHalting.CornerCoordinateTransport
