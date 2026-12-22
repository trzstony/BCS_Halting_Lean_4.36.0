module

public import Papers.LowTotalDegree.TupleFiberAverages
import Mathlib.Tactic

/-! Form the weighted L² triangle on the conditional seed and point experiment,
then derive the manuscript's cross-seed disagreement bound with its exact
constant nine. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset

variable {J E : Type*} [NormedAddCommGroup E]

/-- Square root of the weighted mean-square distance; weights may be zero. -/
noncomputable def weightedRMS (s : Finset J) (w : J → ℝ) (p q : J → E) : ℝ :=
  Real.sqrt (∑ j ∈ s, w j * ‖p j - q j‖ ^ 2)

theorem weightedRMS_nonneg (s : Finset J) (w : J → ℝ) (p q : J → E) :
    0 ≤ weightedRMS s w p q := Real.sqrt_nonneg _

theorem weightedRMS_sq (s : Finset J) (w : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (p q : J → E) : weightedRMS s w p q ^ 2 = ∑ j ∈ s, w j * ‖p j - q j‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun j hj => mul_nonneg (hw j hj) (sq_nonneg _))

private theorem weighted_cross (s : Finset J) (w f g : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) :
    (∑ j ∈ s, w j * (f j * g j)) ≤
      Real.sqrt (∑ j ∈ s, w j * f j ^ 2) * Real.sqrt (∑ j ∈ s, w j * g j ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun j => Real.sqrt (w j) * f j)
    (fun j => Real.sqrt (w j) * g j)
  have he (a b : J → ℝ) :
      (∑ j ∈ s, (Real.sqrt (w j) * a j) * (Real.sqrt (w j) * b j)) =
        ∑ j ∈ s, w j * (a j * b j) := by
    refine sum_congr rfl fun j hj => ?_
    calc
      _ = (Real.sqrt (w j)) ^ 2 * (a j * b j) := by ring
      _ = _ := by rw [Real.sq_sqrt (hw j hj)]
  have hs (a : J → ℝ) : (∑ j ∈ s, (Real.sqrt (w j) * a j) ^ 2) =
      ∑ j ∈ s, w j * a j ^ 2 := by
    simp only [pow_two]
    exact he a a
  simpa only [he, hs] using h

theorem weightedRMS_triangle (s : Finset J) (w : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (p q r : J → E) : weightedRMS s w p r ≤ weightedRMS s w p q + weightedRMS s w q r := by
  let f := fun j => ‖p j - q j‖
  let g := fun j => ‖q j - r j‖
  have h (j : J) (hj : j ∈ s) :
      w j * ‖p j - r j‖ ^ 2 ≤ w j * (f j + g j) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_norm_sub_add_norm_sub _ _ _) 2) (hw j hj)
  have he : (∑ j ∈ s, w j * (f j + g j) ^ 2) =
      (∑ j ∈ s, w j * f j ^ 2) + (∑ j ∈ s, w j * g j ^ 2) + 2 * ∑ j ∈ s, w j * (f j * g j) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hc := weighted_cross s w f g hw
  change (∑ j ∈ s, w j * (f j * g j)) ≤ weightedRMS s w p q * weightedRMS s w q r at hc
  have hd := sum_le_sum h
  rw [he] at hd
  change (∑ j ∈ s, w j * ‖p j - r j‖ ^ 2) ≤
    (∑ j ∈ s, w j * ‖p j - q j‖ ^ 2) + (∑ j ∈ s, w j * ‖q j - r j‖ ^ 2) + _ at hd
  rw [← weightedRMS_sq s w hw p r, ← weightedRMS_sq s w hw p q, ← weightedRMS_sq s w hw q r] at hd
  apply (pow_le_pow_iff_left₀ (weightedRMS_nonneg _ _ _ _)
    (add_nonneg (weightedRMS_nonneg _ _ _ _) (weightedRMS_nonneg _ _ _ _))
    (by decide : 2 ≠ 0)).mp
  nlinarith only [hd, hc]

/-- The three actual comparison distances can be charged separately in L².
The seed-variance premise is the factor-two estimate on the same conditional
experiment, and the separation premise comes from the two decoded polynomials. -/
theorem reseed_metric_nine (s : Finset J) (w : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (q p p' B R : J → E) {Δ h e a : ℝ} (hΔ : (9 : ℝ) / 10 ≤ Δ)
    (hh : 0 ≤ h) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hqp : weightedRMS s w q p ≤ Real.sqrt e)
    (hpB : weightedRMS s w p B ≤ Real.sqrt e)
    (hBR : weightedRMS s w B R ≤ Real.sqrt a)
    (hseed : weightedRMS s w p p' ^ 2 ≤ 2 * weightedRMS s w p R ^ 2)
    (hsep : Δ * h ≤ weightedRMS s w q p' ^ 2) :
    h ≤ 9 * (e + a) := by
  have hθ := Real.sqrt_nonneg 2
  have hR := (weightedRMS_triangle s w hw p B R).trans (add_le_add hpB hBR)
  have hp' : weightedRMS s w p p' ≤ Real.sqrt 2 * weightedRMS s w p R := by
    apply (pow_le_pow_iff_left₀ (weightedRMS_nonneg _ _ _ _)
      (mul_nonneg hθ (weightedRMS_nonneg _ _ _ _)) (by decide : 2 ≠ 0)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hseed
  have hs := Real.sqrt_le_sqrt hsep
  rw [Real.sqrt_sq (weightedRMS_nonneg _ _ _ _)] at hs
  apply cross_seed_nine hΔ hh he ha
  have h := hs.trans ((weightedRMS_triangle s w hw q p p').trans
    (add_le_add hqp (hp'.trans (mul_le_mul_of_nonneg_left hR hθ))))
  rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith only [h]

end Papers.LowTotalDegree.Tuple
