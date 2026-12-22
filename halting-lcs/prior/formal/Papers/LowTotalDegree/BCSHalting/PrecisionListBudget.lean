module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Explicit loss budgets for growing lists of tests. The list length is
permitted to depend arbitrarily on both the input and the precision. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionListBudget

def slack (n N : ℕ) : ℚ :=
  1 / ((n : ℚ) ^ 2 * ((N : ℚ) + 1) ^ 2)

def tolerance (n N : ℕ) (bounds : List ℚ) : ℚ := bounds.foldl min (slack n N)

theorem slack_pos {n : ℕ} (hn : 0 < n) (N : ℕ) : 0 < slack n N := by
  unfold slack
  positivity

theorem fold_min_pos {a : ℚ} (ha : 0 < a) (bounds : List ℚ) (h : ∀ b ∈ bounds, 0 < b) :
    0 < bounds.foldl min a := by
  induction bounds generalizing a with
  | nil => exact ha
  | cons b bs ih =>
    exact ih (lt_min ha (h b List.mem_cons_self)) (fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem choose_tolerance {n : ℕ} (hn : 0 < n) (N : ℕ) (bounds : List ℚ)
    (h : ∀ b ∈ bounds, 0 < b) : 0 < tolerance n N bounds :=
  fold_min_pos (slack_pos hn N) bounds h

theorem fold_min_le (a : ℚ) (bounds : List ℚ) : bounds.foldl min a ≤ a := by
  induction bounds generalizing a with
  | nil => exact le_rfl
  | cons b bs ih => exact (ih (min a b)).trans (min_le_left _ _)

theorem fold_min_le_member (a : ℚ) (bounds : List ℚ) {b : ℚ} (hb : b ∈ bounds) :
    bounds.foldl min a ≤ b := by
  induction bounds generalizing a with
  | nil => contradiction
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (fold_min_le (min a b) cs).trans (min_le_right _ _)
    · exact ih (min a c) hb

theorem sqrt_slack {n : ℕ} (hn : 0 < n) (N : ℕ) :
    Real.sqrt (slack n N : ℝ) = 1 / ((n : ℝ) * ((N : ℝ) + 1)) := by
  rw [slack]
  push_cast
  rw [← mul_pow, Real.sqrt_div (by norm_num), Real.sqrt_one,
    Real.sqrt_sq (show 0 ≤ (n : ℝ) * ((N : ℝ)+1) by positivity)]

/-- The accumulated slack over the queried words vanishes, independently
of how fast their number grows. -/
theorem sqrt_slack_budget {n N L : ℕ} (hn : 0 < n) (hL : L ≤ N) :
    (L : ℝ) * Real.sqrt (slack n N : ℝ) ≤ 1 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL' : (L : ℝ) ≤ N := by exact_mod_cast hL
  rw [sqrt_slack hn, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hn']
  nlinarith only [mul_le_mul_of_nonneg_right hL' hn'.le, hn']

end Papers.LowTotalDegree.BCSHalting.PrecisionListBudget
