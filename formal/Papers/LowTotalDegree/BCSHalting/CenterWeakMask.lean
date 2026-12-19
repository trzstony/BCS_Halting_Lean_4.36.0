module

public import Papers.LowTotalDegree.BCSHalting.CenterSoftSign
public import Papers.LowTotalDegree.BCSHalting.CenterSignRounding
import Mathlib.Tactic

/-! Soft approximants to the actual weak-mean event {|m| ≤ 0.9}.
Their masked means have the exact norm cap in the spectral limit. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterWeakMask

open Matrix CenterSignRounding CenterSoftSign
open scoped BigOperators Matrix.Norms.Frobenius

def weakTransform (x : ℝ) : ℝ := 9 / 10 - |x|

def softMask (k x : ℝ) : ℝ := (1 + soft k (weakTransform x)) / 2

theorem weakTransform_bound {x : ℝ} (hx : |x| ≤ 1) : |weakTransform x| ≤ 1 := by
  apply abs_le.mpr
  unfold weakTransform
  constructor <;> linarith only [hx, abs_nonneg x]

theorem weakTransform_lipschitz (x y : ℝ) :
    |weakTransform x - weakTransform y| ≤ 1 * |x - y| := by
  unfold weakTransform
  rw [show 9 / 10 - |x| - (9 / 10 - |y|) = -(|x| - |y|) by ring, abs_neg, one_mul]
  exact abs_abs_sub_abs_le_abs_sub x y

theorem mask_support {k x : ℝ} (hk : 0 < k) (hx : softMask k x ≠ 0) :
    |x| ≤ 9 / 10 + 2 / k := by
  by_contra h
  have hProd : k * (|x| - 9 / 10) > 2 := by
    have h' : 2 / k < |x| - 9 / 10 := by linarith only [lt_of_not_ge h]
    have h'' := (div_lt_iff₀ hk).mp h'
    linarith only [h'']
  have hCut : soft k (weakTransform x) = -1 := by
    apply soft_neg_one_of_mul_le
    unfold weakTransform
    linarith only [hProd]
  exact hx (by rw [softMask, hCut]; norm_num)

theorem weighted_mask_sq {k : ℝ} (hk : 0 < k) (x : ℝ) :
    (softMask k x * x) ^ 2 ≤ (9 / 10 + 2 / k) ^ 2 * softMask k x ^ 2 := by
  by_cases hx : softMask k x = 0
  · simp [hx]
  have hS := (sq_le_sq₀ (abs_nonneg x) (by positivity)).2 (mask_support hk hx)
  rw [sq_abs] at hS
  rw [mul_pow, mul_comm ((9 / 10 + 2 / k) ^ 2)]
  exact mul_le_mul_of_nonneg_left hS (sq_nonneg _)

variable {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
variable (A : Atoms J n)

theorem finite_masked_norm_sq {k : ℝ} (hk : 0 < k) (f : J → ℝ) :
    ‖form A (fun j => softMask k (f j)) * form A f‖ ^ 2 ≤
      (9 / 10 + 2 / k) ^ 2 * ‖form A (fun j => softMask k (f j))‖ ^ 2 := by
  rw [form_mul, norm_sq_form, norm_sq_form, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (weighted_mask_sq hk (f j)) (weight_nonneg A j)
  nlinarith only [h]

end Papers.LowTotalDegree.BCSHalting.CenterWeakMask
