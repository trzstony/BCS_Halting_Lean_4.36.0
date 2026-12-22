module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Scalar telescope for the new 160-check argument in main.tex §3.
The separate quantitative operator estimates provide the hypotheses called M6. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting
open Finset

theorem finite_check_budget (d m : ℕ → ℝ) (s : ℝ)
    (hd0 : d 0 ≤ 3 * s ^ 2) (hdn : ∀ k, 0 ≤ d k)
    (hd : ∀ k, d (k + 1) ≤ (3 / 4) * d k + 75 * s ^ 4)
    (hm : ∀ k, m k - 2 * d k - 40 * s ^ 4 ≤ m (k + 1)) (k : ℕ) :
    d k ≤ ((3 / 4 : ℝ) ^ k) * (3 * s ^ 2) + 300 * s ^ 4 ∧
    (∑ j ∈ range k, d j) ≤ 12 * s ^ 2 + 300 * k * s ^ 4 ∧
    m 0 - 24 * s ^ 2 - 640 * k * s ^ 4 ≤ m k := by
  have hdec (j : ℕ) : d j ≤ ((3 / 4 : ℝ) ^ j) * (3 * s ^ 2) + 300 * s ^ 4 := by
    induction j with
    | zero =>
      simpa only [pow_zero, one_mul] using hd0.trans
        (le_add_of_nonneg_right (by positivity : 0 ≤ 300 * s ^ 4))
    | succ j ih =>
      rw [pow_succ]
      have h := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      linarith only [hd j, h]
  have htel (j : ℕ) : (∑ i ∈ range j, d i) / 4 ≤ d 0 - d j + 75 * j * s ^ 4 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith only [ih, hd j]
  have ht (j : ℕ) : m 0 - 2 * (∑ i ∈ range j, d i) - 40 * j * s ^ 4 ≤ m j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith only [ih, hm j]
  have hsum : (∑ j ∈ range k, d j) ≤ 12 * s ^ 2 + 300 * k * s ^ 4 := by
    linarith only [htel k, hd0, hdn k]
  exact ⟨hdec k, hsum, by linarith only [hsum, ht k]⟩

theorem one_sixty_check_budget (d m : ℕ → ℝ) (mref : ℝ)
    (hd0 : d 0 ≤ 3 * (1 / 4096 : ℝ) ^ 2) (hdn : ∀ k, 0 ≤ d k)
    (hm0 : mref - (1 / 4096 : ℝ) ^ 2 ≤ m 0)
    (hd : ∀ k, d (k + 1) ≤ (3 / 4) * d k + 75 * (1 / 4096 : ℝ) ^ 4)
    (hm : ∀ k, m k - 2 * d k - 40 * (1 / 4096 : ℝ) ^ 4 ≤ m (k + 1)) :
    d 160 < (1 / 4096 : ℝ) ^ 2 ∧
    (∑ j ∈ range 160, d j) ≤ 13 * (1 / 4096 : ℝ) ^ 2 ∧
    mref - 26 * (1 / 4096 : ℝ) ^ 2 ≤ m 160 := by
  obtain ⟨hh, hsum, hmass⟩ := finite_check_budget d m (1 / 4096)
    hd0 hdn hd hm 160
  norm_num at hh hsum hmass hm0 ⊢
  exact ⟨by linarith only [hh], by linarith only [hsum], by linarith only [hm0, hmass]⟩

end Papers.LowTotalDegree.BCSHalting
