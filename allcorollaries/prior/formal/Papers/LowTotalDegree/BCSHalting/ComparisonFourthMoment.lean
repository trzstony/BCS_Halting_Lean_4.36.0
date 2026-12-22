module

public import Papers.LowTotalDegree.BCSHalting.ComparisonGapScalars
public import Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
import Mathlib.Tactic

/-! The spectral fourth-moment estimate for the average of two reflections. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix QuantumParallelRepetition
open scoped ComplexOrder MatrixOrder

variable {N : Type} [Fintype N] [DecidableEq N]

noncomputable def quadratic (R : Matrix N N ℂ) : Matrix N N ℂ :=
  (2 : ℝ) • R ^ 2 - 1

/-- Lift the exact real quartic certificate to a Loewner inequality. -/
theorem spectral_fourth_moment (R : Matrix N N ℂ) (hR : R.IsHermitian)
    (hlo : -1 ≤ R) (hhi : R ≤ 1) :
    (64 : ℝ) • quadratic R ^ 2 ≤ (277 : ℝ) • 1 - (363 : ℝ) • R +
      (150 : ℝ) • quadratic R := by
  have hself : IsSelfAdjoint R := hR
  have hl : ∀ z ∈ spectrum ℝ R, (-1 : ℝ) ≤ z := by
    apply (algebraMap_le_iff_le_spectrum hself).mp
    simpa only [map_neg, map_one] using hlo
  have hu : ∀ z ∈ spectrum ℝ R, z ≤ (1 : ℝ) := by
    apply (le_algebraMap_iff_spectrum_le hself).mp
    simpa only [map_one] using hhi
  let q (z : ℝ) := 2 * z ^ 2 - 1
  have hqc : cfc q R = quadratic R := by
    unfold q quadratic
    rw [cfc_sub (fun z : ℝ => 2*z^2) (fun _ => 1) R (by fun_prop) (by fun_prop),
      cfc_const_mul 2 (fun z : ℝ => z^2) R (by fun_prop),
      cfc_pow_id R 2 hself, cfc_const_one ℝ R hself]
  have hr : cfc (fun z : ℝ => 277 - 363 * z + 150 * q z) R =
      (277 : ℝ) • 1 - (363 : ℝ) • R + (150 : ℝ) • quadratic R := by
    rw [cfc_add (a := R) (fun z : ℝ => 277 - 363*z) (fun z => 150*q z)
        (by fun_prop) (by dsimp [q]; fun_prop),
      cfc_sub (fun _ : ℝ => 277) (fun z => 363*z) R (by fun_prop) (by fun_prop),
      cfc_const 277 R hself, cfc_const_mul_id 363 R hself,
      cfc_const_mul 150 q R (by dsimp [q]; fun_prop), hqc, Algebra.algebraMap_eq_smul_one]
  have hL : cfc (fun z : ℝ => 64 * (q z)^2) R = (64 : ℝ) • quadratic R ^ 2 := by
    rw [cfc_const_mul 64 (fun z => (q z)^2) R (by dsimp [q]; fun_prop),
      cfc_pow q 2 R (by dsimp [q]; fun_prop) hself, hqc]
  rw [← hL, ← hr]
  refine (cfc_le_iff _ _ _ (by dsimp [q]; fun_prop) (by dsimp [q]; fun_prop) hself).mpr ?_
  intro z hz
  have h := ComparisonGapScalars.spectral_certificate z (hl z hz) (hu z hz)
  dsimp [q]
  linarith only [h]

/-- The state need not commute with the reflection average. -/
theorem state_fourth_moment (ρ : DensityMatrix N) (R : Matrix N N ℂ) (hR : R.IsHermitian)
    (hlo : -1 ≤ R) (hhi : R ≤ 1) :
    64 * expect ρ (quadratic R ^ 2) ≤ 277 - 363 * expect ρ R + 150 * expect ρ (quadratic R) := by
  have h := trace_mul_posSemidef_nonneg ρ.positive (Matrix.nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr (spectral_fourth_moment R hR hlo hhi)))
  simp only [mul_sub, mul_add, Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_add,
    trace_smul, Complex.add_re, Complex.sub_re, Complex.real_smul, ρ.trace_one,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  exact sub_nonneg.mp h

/-- The finite row-law form of the fourth-moment bound, valid with zero weights. -/
theorem weighted_fourth_moment {T : Type} [Fintype T]
    (ρ : DensityMatrix N) (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hp₁ : ∑ t, p t = 1)
    (R : T → Matrix N N ℂ) (hR : ∀ t, (R t).IsHermitian)
    (hlo : ∀ t, -1 ≤ R t) (hhi : ∀ t, R t ≤ 1) :
    64 * (∑ t, p t * expect ρ (quadratic (R t) ^ 2)) ≤
      277 - 363 * (∑ t, p t * expect ρ (R t)) +
        150 * (∑ t, p t * expect ρ (quadratic (R t))) := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset T)) fun t _ =>
    mul_le_mul_of_nonneg_left (state_fourth_moment ρ (R t) (hR t) (hlo t) (hhi t)) (hp t)
  have hl (t : T) : p t * (64 * expect ρ (quadratic (R t) ^ 2)) =
      64 * (p t * expect ρ (quadratic (R t) ^ 2)) := by ring
  have hr (t : T) : p t * (277 - 363 * expect ρ (R t) + 150 * expect ρ (quadratic (R t))) =
      277 * p t - 363 * (p t * expect ρ (R t)) + 150 * (p t * expect ρ (quadratic (R t))) := by ring
  simpa only [hl, hr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hp₁, mul_one] using h

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
