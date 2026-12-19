module

public import Papers.LowTotalDegree.BCSHalting.ALTMatrixHilbert
public import Papers.LowTotalDegree.BCSHalting.PolarCornerError
import Mathlib.Tactic

/-! The entrywise lazy-walk conjugation average for arbitrary contractions,
and its real quadratic energy in the ambient Hilbert–Schmidt space. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullLocalEnergy

open Matrix ALTMatrixHilbert PolarCornerError EffectiveConjugationError
open scoped Matrix.Norms.Frobenius ComplexOrder InnerProductSpace

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

def localMap (V : M) : M →ₗ[ℂ] M where
  toFun X := ((1 / 2 : ℝ) : ℂ) • (V * X * Vᴴ + Vᴴ * X * V)
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' a X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    exact smul_comm _ _ _

omit [DecidableEq n] in
theorem localMap_apply (V X : M) :
    localMap V X = ((1 / 2 : ℝ) : ℂ) • (V * X * Vᴴ + Vᴴ * X * V) := rfl

def localEnergy (V X : M) : ℝ := (Xᴴ * (X - localMap V X)).trace.re

theorem localMap_contraction (V X : M) (hL : (1 - Vᴴ * V).PosSemidef)
    (hR : (1 - V * Vᴴ).PosSemidef) :
    ‖localMap V X‖ ≤ ‖X‖ := by
  have h₁ : ‖V * X * Vᴴ‖ ≤ ‖X‖ := by
    have h := right_contraction Vᴴ (V * X) (by
      rwa [conjTranspose_conjTranspose])
    exact h.trans (left_contraction V X hL)
  have h₂ : ‖Vᴴ * X * V‖ ≤ ‖X‖ := by
    have h := left_contraction Vᴴ X (by
      rwa [conjTranspose_conjTranspose])
    exact (right_contraction V (Vᴴ * X) hR).trans h
  have hSum : ‖V * X * Vᴴ + Vᴴ * X * V‖ ≤ 2 * ‖X‖ :=
    (norm_add_le _ _).trans (by linarith only [h₁, h₂])
  rw [localMap_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith only [hSum]

theorem re_trace_mul_abs_le (X Y : M) : |(Xᴴ * Y).trace.re| ≤ ‖X‖ * ‖Y‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← inner_coord, ← norm_coord X, ← norm_coord Y]
  exact norm_inner_le_norm _ _

theorem localEnergy_eq (V X : M) :
    localEnergy V X = ‖X‖ ^ 2 - (Xᴴ * localMap V X).trace.re := by
  rw [localEnergy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, norm_sq_gram]

theorem localEnergy_bounds (V X : M) (hL : (1 - Vᴴ * V).PosSemidef)
    (hR : (1 - V * Vᴴ).PosSemidef) :
    0 ≤ localEnergy V X ∧ localEnergy V X ≤ 2 * ‖X‖ ^ 2 := by
  have h := (re_trace_mul_abs_le X (localMap V X)).trans
    (mul_le_mul_of_nonneg_left (localMap_contraction V X hL hR) (norm_nonneg _))
  rw [← pow_two] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rw [localEnergy_eq]
  constructor <;> linarith only [h₁, h₂]

omit [DecidableEq n] in
theorem localEnergy_parallelogram (V X Y : M) :
    localEnergy V (X + Y) + localEnergy V (X - Y) =
      2 * localEnergy V X + 2 * localEnergy V Y := by
  simp only [localEnergy, map_add, map_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
  ring

theorem localEnergy_add_le (V X Y : M) (hL : (1 - Vᴴ * V).PosSemidef)
    (hR : (1 - V * Vᴴ).PosSemidef) :
    localEnergy V (X + Y) ≤ 2 * localEnergy V X + 2 * localEnergy V Y := by
  rw [← localEnergy_parallelogram]
  exact le_add_of_nonneg_right (localEnergy_bounds V (X - Y) hL hR).1

end Papers.LowTotalDegree.BCSHalting.CVYFullLocalEnergy
