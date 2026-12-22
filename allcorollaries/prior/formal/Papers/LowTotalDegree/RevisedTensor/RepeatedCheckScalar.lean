module

public import Papers.LowTotalDegree.RevisedTensor.StateCheckProbe
import Mathlib.Tactic

/-! Numerical budget for the 90 successive state-preserving checks. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open scoped BigOperators

/-- Applying the exact one-step M6 recurrences 90 times gives the defect
ceiling and the mass floor used for the higher challenger. -/
theorem ninety_checks_budget (d m : ℕ → ℝ) (mref : ℝ)
    (hd₀ : d 0 ≤ 3 * (1 / 100000 : ℝ) ^ 2)
    (hm₀ : mref - (1 / 100000 : ℝ) ^ 2 ≤ m 0)
    (hd : ∀ k, d (k + 1) ≤ 3 / 4 * d k + 75 * (1 / 100000 : ℝ) ^ 4)
    (hm : ∀ k, m k - d k - 8 * (1 / 100000 : ℝ) ^ 2 ≤ m (k + 1)) :
    d 90 < (1 / 100000 : ℝ) ^ 2 ∧ mref - 991 * (1 / 100000 : ℝ) ^ 2 ≤ m 90 := by
  let s : ℝ := 1 / 100000
  have hinv (k : ℕ) : d k ≤ 3 * s ^ 2 := by
    induction k with
    | zero => exact hd₀
    | succ k ih =>
      have hh := hd k
      change d (k + 1) ≤ 3 / 4 * d k + 75 * s ^ 4 at hh
      calc
        _ ≤ 3 / 4 * (3 * s ^ 2) + 75 * s ^ 4 :=
          hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left ih (by norm_num)) _)
        _ ≤ _ := by norm_num [s]
  have hdec (k : ℕ) : d k ≤ (3 / 4 : ℝ) ^ k * (3 * s ^ 2) + 300 * s ^ 4 := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact hd₀.trans (le_add_of_nonneg_right (by positivity))
    | succ k ih =>
      have hh := hd k
      change d (k + 1) ≤ 3 / 4 * d k + 75 * s ^ 4 at hh
      have hh' : (3 / 4 : ℝ) * d k ≤
          3 / 4 * ((3 / 4 : ℝ) ^ k * (3 * s ^ 2) + 300 * s ^ 4) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      rw [pow_succ]
      linarith only [hh, hh']
  have hmass (k : ℕ) : mref - (1 + 11 * (k : ℝ)) * s ^ 2 ≤ m k := by
    induction k with
    | zero => simpa [s] using hm₀
    | succ k ih =>
      have hh := hm k
      change m k - d k - 8 * s ^ 2 ≤ m (k + 1) at hh
      push_cast
      linarith only [hh, ih, hinv k]
  refine ⟨(hdec 90).trans_lt (by norm_num [s]), ?_⟩
  simpa only [Nat.cast_ofNat, show (1 + 11 * 90 : ℝ) = 991 by norm_num, s] using hmass 90

end Papers.LowTotalDegree.RevisedTensor
