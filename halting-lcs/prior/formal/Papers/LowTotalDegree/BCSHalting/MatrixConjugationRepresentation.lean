module

public import Papers.LowTotalDegree.BCSHalting.EffectiveMatrixSOS
import Mathlib.Tactic

/-! Conjugation by an arbitrary unitary tuple is a genuine representation on
Hilbert--Schmidt space, independent of whether the tuple obeys any relators. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.MatrixConjugationRepresentation

open EffectiveMatrixSOS
open scoped Matrix Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

def vecEquiv : Matrix n n ℂ ≃ₗ[ℂ] HS n where
  __ := vec
  invFun v i j := v.ofLp (i, j)
  left_inv X := by ext i j; rfl
  right_inv v := by
    apply WithLp.ofLp_injective
    funext p
    rcases p with ⟨i, j⟩
    rfl

omit [Fintype n] [DecidableEq n] in
@[simp] theorem vecEquiv_apply (X : Matrix n n ℂ) : vecEquiv X = vec X := rfl
omit [Fintype n] [DecidableEq n] in
@[simp] theorem vec_vecEquiv_symm (v : HS n) : vec (vecEquiv.symm v) = v :=
  vecEquiv.apply_symm_apply v

theorem conjugate_mul (U V : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    conjugate (U * V) X = conjugate U (conjugate V X) := by
  simp [conjugate, Matrix.conjTranspose_mul, mul_assoc]

@[simp] theorem conjugate_one (X : Matrix n n ℂ) : conjugate 1 X = X := by simp [conjugate]

def conjLinear (U : unitary (Matrix n n ℂ)) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := conjugate U
  map_add' X Y := by simp [conjugate, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [conjugate]

@[simp] theorem conjLinear_apply (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    conjLinear U X = conjugate U X := rfl

def conjEquiv (U : unitary (Matrix n n ℂ)) : Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ where
  __ := conjLinear U
  invFun := conjugate U⁻¹
  left_inv X := by
    change conjugate U⁻¹ (conjugate U X) = X
    rw [← conjugate_mul, inv_mul_cancel, conjugate_one]
  right_inv X := by
    change conjugate U (conjugate U⁻¹ X) = X
    rw [← conjugate_mul, mul_inv_cancel, conjugate_one]

@[simp] theorem conjEquiv_apply (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    conjEquiv U X = conjugate U X := rfl

theorem norm_conjugate (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    ‖conjugate U X‖ = ‖X‖ :=
  (SlofstraSixRows.frobenius_mul_unitary (star U) _).trans
    (SlofstraSixRows.frobenius_unitary_mul U _)

def action (U : unitary (Matrix n n ℂ)) : HS n ≃ₗᵢ[ℂ] HS n where
  toLinearEquiv := (vecEquiv.symm.trans (conjEquiv U)).trans vecEquiv
  norm_map' v := by
    change ‖vec (conjugate U (vecEquiv.symm v))‖ = ‖v‖
    rw [norm_vec, norm_conjugate, ← norm_vec, vec_vecEquiv_symm]

@[simp] theorem action_apply_vec (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    action U (vec X) = vec (conjugate U X) := by
  change vec (conjugate U (vecEquiv.symm (vecEquiv X))) = _
  rw [vecEquiv.symm_apply_apply]

def rep : unitary (Matrix n n ℂ) →* (HS n ≃ₗᵢ[ℂ] HS n) where
  toFun := action
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    rw [← vec_vecEquiv_symm v, action_apply_vec, conjugate_one]
    rfl
  map_mul' U V := by
    apply LinearIsometryEquiv.ext
    intro v
    rw [← vec_vecEquiv_symm v]
    change action (U * V) (vec (vecEquiv.symm v)) = action U (action V (vec (vecEquiv.symm v)))
    rw [action_apply_vec, action_apply_vec, action_apply_vec, conjugate_mul]

theorem rep_apply_normalized (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    rep U (normalizedVec X) = normalizedVec (conjugate U X) := by
  change action U (normalizedVec X) = _
  simp [normalizedVec]

theorem norm_rep_displacement (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    ‖rep U (normalizedVec X) - normalizedVec X‖ =
      ‖(U : Matrix n n ℂ) * X - X * U‖ / Real.sqrt (Fintype.card n : ℝ) := by
  rw [rep_apply_normalized, ← map_sub, norm_normalizedVec]
  congr 1
  let A : Matrix n n ℂ := U
  have h : A * Aᴴ = 1 := Unitary.coe_mul_star_self U
  have he : conjugate U X - X = (A * X - X * A) * Aᴴ := by
    change A * X * Aᴴ - X = _
    simp only [Matrix.sub_mul, mul_assoc, h, Matrix.mul_one]
  rw [he]
  exact SlofstraSixRows.frobenius_mul_unitary (star U) _

end Papers.LowTotalDegree.BCSHalting.MatrixConjugationRepresentation
