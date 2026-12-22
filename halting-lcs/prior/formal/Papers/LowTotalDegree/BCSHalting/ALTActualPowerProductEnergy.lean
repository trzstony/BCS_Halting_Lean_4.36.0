module

public import Papers.LowTotalDegree.BCSHalting.ALTPowerConjugationAverage
public import Papers.LowTotalDegree.BCSHalting.ALTConjugationEnergyProduct
public import Papers.LowTotalDegree.BCSHalting.ALTBadRectangleDefect
import Mathlib.Tactic

/-! Quantitative product stability for the actual smoothing maps,
including their increasing-depth coordinate lifts. The word average
provides an exact commutator semi-norm, as in ALT (5.7). -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualPowerProductEnergy

open Matrix Finset ALTProjectionThreshold ALTActualSymmetricPower ALTBadRectangleDefect
open ALTTracialEnergy ALTMatrixCoarea ALTMatrixSmoothing ALTHermitianCoarea
open ALTPowerConjugationAverage ALTConjugationEnergyProduct ALTSignedMatrixFamily
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d S : Type} [Fintype d] [DecidableEq d] [Fintype S] [Nonempty S]
local notation "M" => Matrix d d ℂ

def dissipation (F : M →ₗ[ℂ] M) (X : M) : ℝ := ‖X‖ ^ 2 - rInner X (F X)

omit [DecidableEq d] in
theorem rInner_symm (A B : M) : rInner A B = rInner B A := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (Aᴴ * B))
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_re, rInner, traceInner] using h.symm

theorem norm_sub_trace (A B : M) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * rInner B A := by
  simp only [frobenius_sq_trace, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re]
  have h : (Aᴴ * B).trace.re = (Bᴴ * A).trace.re := rInner_symm A B
  rw [h]
  change _ = _ - 2 * (Bᴴ * A).trace.re
  ring

theorem average_dissipation_eq (U : S → unitary M) (X : M) :
    energy U X = (2 * (Fintype.card S : ℝ)) * dissipation (conjugationAverage U) X := by
  let h : ℝ := Fintype.card S
  have h0 : 0 < h := by dsimp [h]; positivity
  have he (u : unitary M) :
      ‖(u : M) * X - X * (u : M)‖ ^ 2 = 2 * (‖X‖ ^ 2 - rInner X (conjMap u X)) := by
    rw [comm_norm_eq_conj, norm_sub_trace, show ‖conjMap u X‖ = ‖X‖ from basis_norm u X]
    ring
  have hSum : rInner X (conjugationAverage U X) = h⁻¹ * ∑ j, rInner X (conjMap (U j) X) := by
    rw [conjugationAverage_apply, rInner_smul_right]
    simp only [rInner, traceInner, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, h]
  unfold energy dissipation
  simp_rw [he]
  rw [← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hSum]
  change 2 * (h * ‖X‖ ^ 2 - _) = 2 * h * (‖X‖ ^ 2 - _)
  field_simp

theorem average_residual_sq_le (U : S → unitary M) (X : M) :
    ‖conjugationAverage U X - X‖ ^ 2 ≤ 2 * dissipation (conjugationAverage U) X := by
  let h : ℝ := Fintype.card S
  have h0 : 0 < h := by dsimp [h]; positivity
  let Y (j : S) := conjMap (U j) X - X
  have he : conjugationAverage U X - X = h⁻¹ • ∑ j, Y j := by
    rw [conjugationAverage_apply, show (Fintype.card S : ℝ) = h from rfl]
    simp only [Y, sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
      smul_smul]
    rw [show (Fintype.card S : ℝ) = h from rfl, inv_mul_cancel₀ h0.ne', one_smul]
  have hSq := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ Y) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖Y j‖))
  rw [card_univ] at hSq
  have hSum : (∑ j, ‖Y j‖ ^ 2) = energy U X := by simp only [Y, energy, comm_norm_eq_conj]
  rw [hSum] at hSq
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h0.le), mul_pow]
  refine (mul_le_mul_of_nonneg_left hSq (sq_nonneg h⁻¹)).trans_eq ?_
  rw [average_dissipation_eq]
  change h⁻¹ ^ 2 * (h * (2 * h * _)) = _
  field_simp

theorem finite_average_product_residual (U : S → unitary M) (X Y : M)
    (hX : Contraction X) (hY : Contraction Y) :
    ‖conjugationAverage U (X * Y) - X * Y‖ ≤
      √2 * (√(dissipation (conjugationAverage U) X) +
        √(dissipation (conjugationAverage U) Y)) := by
  let F := conjugationAverage U
  let c : ℝ := 2 * (Fintype.card S : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hE (Z : M) : energy U Z = c * dissipation F Z := average_dissipation_eq U Z
  have hD (Z : M) : 0 ≤ dissipation F Z := by
    have h : 0 ≤ energy U Z := by unfold energy; positivity
    rw [hE] at h
    exact (mul_nonneg_iff_of_pos_left hc).mp h
  have hP : √(dissipation F (X * Y)) ≤ √(dissipation F X) + √(dissipation F Y) := by
    have h := raw_comm_mul_bound U X Y hX hY
    simp_rw [hE, Real.sqrt_mul hc.le, ← mul_add] at h
    exact le_of_mul_le_mul_left h (Real.sqrt_pos.mpr hc)
  have hR : ‖F (X * Y) - X * Y‖ ≤ √2 * √(dissipation F (X * Y)) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sq_sqrt (hD _)]
    exact average_residual_sq_le U (X * Y)
  exact hR.trans (mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _))

theorem actual_power_product_residual {k : Type} [Fintype k] [Nonempty k]
    (U : k → unitary M) (N : ℕ) (X Y : M) (hX : Contraction X) (hY : Contraction Y) :
    ‖(transition U ^ N) (X * Y) - X * Y‖ ≤
      √2 * (√(dissipation (transition U ^ N) X) + √(dissipation (transition U ^ N) Y)) := by
  let m := transition_power_model U N
  let _ : Fintype m.index := m.finite
  let _ : Nonempty m.index := m.inhabited
  have h := finite_average_product_residual m.unit X Y hX hY
  rw [← m.eq_map] at h
  exact h

end Papers.LowTotalDegree.BCSHalting.ALTActualPowerProductEnergy
