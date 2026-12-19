module

public import Mathlib.Analysis.Real.Sqrt
public import Papers.LowTotalDegree.RevisedTensor.OuterError
import Mathlib.Tactic

/-! Exact scalar iteration constants for the 160 checks in the manuscript's
M3-based one-vector argument. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset
open scoped ComplexOrder MatrixOrder

private noncomputable def stepScale : ℝ := 1 / 4096

/-- The 160-step defect bound and its accumulated cost. -/
theorem grid_check_defect_iteration (d : ℕ → ℝ)
    (h0 : d 0 ≤ 3 * (1 / 4096 : ℝ) ^ 2)
    (h : ∀ j, d (j + 1) ≤ 3 / 4 * d j + 75 * (1 / 4096 : ℝ) ^ 4) :
    d 160 < (1 / 4096 : ℝ) ^ 2 ∧
    (∑ j ∈ range 160, d j) ≤ 13 * (1 / 4096 : ℝ) ^ 2 ∧
    (∑ j ∈ range 160, d j) ≤ 12 * (1 / 4096 : ℝ) ^ 2 + 300 * 160 * (1 / 4096 : ℝ) ^ 4 := by
  let s := stepScale
  change d 0 ≤ 3 * s ^ 2 at h0
  change ∀ j, d (j + 1) ≤ 3 / 4 * d j + 75 * s ^ 4 at h
  have hd (j : ℕ) : d j ≤ 3 * s ^ 2 * (3 / 4 : ℝ) ^ j + 300 * s ^ 4 := by
    induction j with
    | zero => simpa only [pow_zero, mul_one] using h0.trans (le_add_of_nonneg_right (by positivity))
    | succ j ih =>
      rw [pow_succ (3 / 4 : ℝ) j]
      linarith [h j, mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have he (j : ℕ) : (∑ k ∈ range j, (3 / 4 : ℝ) ^ k) = 4 * (1 - (3 / 4 : ℝ) ^ j) := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [sum_range_succ, ih, pow_succ]; ring
  have hsum : (∑ j ∈ range 160, d j) ≤ 12 * s ^ 2 + 300 * 160 * s ^ 4 := by
    refine (sum_le_sum fun j _ => hd j).trans ?_
    rw [sum_add_distrib, ← Finset.mul_sum, he, sum_const, card_range, nsmul_eq_mul]
    have ht : 0 ≤ (3 / 4 : ℝ) ^ 160 := by positivity
    have hs : 0 ≤ s ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg ht hs]
  refine ⟨(hd 160).trans_lt ?_, hsum.trans ?_, hsum⟩ <;> norm_num [s, stepScale]

/-- Accumulate the exact manuscript mass recurrence for the 160 checks. -/
theorem grid_check_mass_iteration (d m : ℕ → ℝ) (μ : ℝ)
    (h0 : d 0 ≤ 3 * (1 / 4096 : ℝ) ^ 2)
    (hd : ∀ j, d (j + 1) ≤ 3 / 4 * d j + 75 * (1 / 4096 : ℝ) ^ 4)
    (hm0 : μ - (1 / 4096 : ℝ) ^ 2 ≤ m 0)
    (hm : ∀ j, m (j + 1) ≥ m j - 2 * d j - 40 * (1 / 4096 : ℝ) ^ 4) :
    μ - 26 * (1 / 4096 : ℝ) ^ 2 ≤ m 160 := by
  let s := stepScale
  change μ - s ^ 2 ≤ m 0 at hm0
  change ∀ j, m (j + 1) ≥ m j - 2 * d j - 40 * s ^ 4 at hm
  have htel (j : ℕ) :
      μ - s ^ 2 - 2 * (∑ k ∈ range j, d k) - 40 * (j : ℝ) * s ^ 4 ≤ m j := by
    induction j with
    | zero => simpa using hm0
    | succ j ih => rw [sum_range_succ, Nat.cast_succ]; linarith [hm j]
  have hsum := (grid_check_defect_iteration d h0 hd).2.2
  change (∑ j ∈ range 160, d j) ≤ 12 * s ^ 2 + 300 * 160 * s ^ 4 at hsum
  have hmass := htel 160
  simp only [s, stepScale] at hmass hsum
  norm_num at hmass hsum ⊢
  linarith

/-- The repeated coefficient contraction ensures that the two mixed-probe
covariances together remain in the admissible challenger set. -/
theorem grid_probe_contraction_160 :
    2 * ((1 / 4096 : ℝ) ^ 2)⁻¹ * (7 / 8 : ℝ) ^ 160 < 1 := by
  norm_num

/-- Explicit error bound after replacing the regularized product and removing
the 160 checks. -/
theorem grid_outer_telescope_constant :
    √(1 / 4096 : ℝ) + (1 / 4096 : ℝ) +
      √(13 * 160 : ℝ) * (1 / 4096 : ℝ) +
      4 * 160 * (1 / 4096 : ℝ) ^ 2 < 3 / 100 := by
  have h₁ : √(1 / 4096 : ℝ) = 1 / 64 := by
    rw [show (1 / 4096 : ℝ) = (1 / 64 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h₂ : √(13 * 160 : ℝ) ≤ 46 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  rw [h₁]
  calc
    _ ≤ 1 / 64 + (1 / 4096 : ℝ) + 46 * (1 / 4096 : ℝ) + 4 * 160 * (1 / 4096 : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h₂ (by norm_num : (0 : ℝ) ≤ 1 / 4096)
      linarith only [hmul]
    _ < _ := by norm_num

open Matrix RevisedTensor in
/-- The exact final contradiction after the manuscript's centered third-ratio
bound. This version admits the `1−2s` mass at `s=2⁻¹²`. -/
theorem grid_four_copy_contradiction {N I : Type*} [Fintype N] [Fintype I] [DecidableEq N]
    (W : I → Matrix N N ℂ) (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (d : I → ℝ) (hd : ∀ i, 0 < d i)
    (hcap : (X * X - ∑ i, W i * W i).PosSemidef)
    (hm : 1 - (1 / 4096 : ℝ) ≤ (∑ i, W i * W i).trace.re)
    (hOuter : (∑ i, ∑ j, ∑ k, hsSquare (tripleProduct W X⁻¹ i j k)) / 2 - 1 / 25 <
      tripleOuter W X⁻¹ d) : False := by
  have h := four_copy_bound_of_marginal W hW hX ht d hd hcap
  dsimp only at h
  have hp := (state_pair_triple_mass W hW hX ht hcap).1
  let n₂ := ∑ i, ∑ j, hsSquare (pairProduct W X⁻¹ i j)
  have hpair : (2047 / 2048 : ℝ) ≤ n₂ := by
    change _ ≤ n₂ at hp
    linarith
  have hs : (2047 / 2048 : ℝ) ^ 2 ≤ n₂ ^ 2 :=
    (sq_le_sq₀ (by norm_num) (by linarith : 0 ≤ n₂)).2 hpair
  have hh : (1 / 25 : ℝ) < n₂ ^ 2 / 16 := by linarith
  have hUpper := h.2
  change tripleOuter W X⁻¹ d ≤
    (∑ i, ∑ j, ∑ k, hsSquare (tripleProduct W X⁻¹ i j k)) / 2 - n₂ ^ 2 / 16 at hUpper
  linarith

end Papers.LowTotalDegree.Grid
