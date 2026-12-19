module
public import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationBound
public import Papers.LowTotalDegree.BCSHalting.CenterRankClassAlgebra
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! Coordinate expectation transported to the original matrix space:
bounded sequences stay bounded and trace orthogonality is exact. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankExpectation
open Matrix CenterBlockTwirl CenterRankClassAlgebra CenterBlockRealTwirl
open scoped MatrixOrder ComplexOrder

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable (n r : J → ℕ)
local notation "IX" => (Σ j, Fin (n j) × Fin (r j))
local notation "D" => Matrix IX IX ℂ
local notation "A" => Matrix I I ℂ

def ambient (n r : J → ℕ)
    (T : Matrix (Σ j, Fin (n j) × Fin (r j)) (Σ j, Fin (n j) × Fin (r j)) ℂ ≃⋆ₐ[ℂ] A) :
    A →ₗ[ℂ] A where
  toFun X := T (E n r (T.symm X))
  map_add' X Y := by
    change T (Elinear n r (T.symm (X + Y))) = T (Elinear n r (T.symm X)) +
      T (Elinear n r (T.symm Y))
    rw [map_add, map_add, map_add]
  map_smul' c X := by
    change T (Elinear n r (T.symm (c • X))) = c • T (Elinear n r (T.symm X))
    rw [map_smul, map_smul, map_smul]

variable (e : Matrix (Σ j : J, Fin (n j) × Fin (r j))
  (Σ j : J, Fin (n j) × Fin (r j)) ℂ ≃⋆ₐ[ℂ] Matrix I I ℂ)

omit [DecidableEq I] in
theorem ambient_apply (X : A) : ambient n r e X = e (E n r (e.symm X)) := rfl

theorem ambient_mem (X : A) : ambient n r e X ∈ rankAlgebra n r e :=
  (in_rankAlgebra n r e _).2 ⟨partialMean n r (e.symm X), rfl⟩

variable [∀ j, NeZero (r j)]

theorem ambient_fix (Y : A) (hY : Y ∈ rankAlgebra n r e) : ambient n r e Y = Y := by
  obtain ⟨Y, rfl⟩ := (in_rankAlgebra n r e _).1 hY
  rw [ambient_apply]
  change e (E n r (e.symm (e (embed n r Y)))) = e (embed n r Y)
  rw [e.symm_apply_apply, E_embed]

theorem ambient_orthogonal (X Y : A) (hY : Y ∈ rankAlgebra n r e) :
    (Yᴴ * (X - ambient n r e X)).trace = 0 := by
  obtain ⟨Y, rfl⟩ := (in_rankAlgebra n r e _).1 hY
  rw [ambient_apply]
  change ((e (embed n r Y))ᴴ * (X - e (E n r (e.symm X)))).trace = _
  conv_lhs =>
    enter [1, 2, 1]
    rw [← e.apply_symm_apply X]
  rw [← map_sub, ← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul, Matrix.trace_map]
  exact E_trace_orthogonal n r Y _

omit [∀ j, NeZero (r j)] in
theorem ambient_right_support (Y X : A) (hY : Y ∈ rankAlgebra n r e) :
    ambient n r e (X * Y) = ambient n r e X * Y := by
  obtain ⟨Y, rfl⟩ := (in_rankAlgebra n r e _).1 hY
  simp only [ambient_apply, transported, map_mul, StarAlgEquiv.symm_apply_apply]
  rw [E_mul_embed]
  exact map_mul e _ _

open scoped Matrix.Norms.L2Operator in
theorem ambient_opNorm (X : A) : ‖ambient n r e X‖ ≤ ‖X‖ := by
  rw [ambient_apply, StarAlgEquiv.norm_map, ← StarAlgEquiv.norm_map e.symm X]
  exact E_contraction n r (e.symm X)

open scoped Matrix.Norms.L2Operator in
theorem ambient_contraction (X : A) (hX : (1 - Xᴴ * X).PosSemidef) :
    (1 - (ambient n r e X)ᴴ * ambient n r e X).PosSemidef := by
  have hx₀ : (0 : A) ≤ Xᴴ * X := (posSemidef_conjTranspose_mul_self _).nonneg
  have hx₁ : ‖Xᴴ * X‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ hx₀).2 (Matrix.le_iff.mpr hX)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two, pow_le_one_iff_of_nonneg
    (norm_nonneg _) (by decide : 2 ≠ 0)] at hx₁
  have hy := (ambient_opNorm n r e X).trans hx₁
  have hy₀ : (0 : A) ≤ (ambient n r e X)ᴴ * ambient n r e X :=
    (posSemidef_conjTranspose_mul_self _).nonneg
  apply Matrix.le_iff.mp
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ hy₀).1
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two]
  exact pow_le_one₀ (norm_nonneg _) hy

end Papers.LowTotalDegree.BCSHalting.CenterRankExpectation
