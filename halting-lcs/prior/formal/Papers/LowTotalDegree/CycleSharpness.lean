module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Arithmetic of the finite-cycle sharpness example

Source: `label-free-final.tex`, Section 2.4 (Proposition `prop:sharp`), the paragraph
"The middle fraction".

## Main results

* `choose_div_cube` — `C(w+2, 3) / w³ = 1/6 + 1/(2w) + 1/(3w²)`.
* `middle_fraction_le_inv` — `1/(1 + b^{a-h} + b^{h+d}) ≤ 1/b` unless `a ≤ h ≤ -d`.
* `excess_le` — with `b = w`, `n = w²`, `w = 2k+1`, the excess over `1/6` is at most `7/(2w)`.
-/

@[expose] public section

namespace Papers.LowTotalDegree

open Finset

/-- `C(w+2, 3) / w³ = 1/6 + 1/(2w) + 1/(3w²)`. -/
theorem choose_div_cube {w : ℕ} (hw : 0 < w) :
    ((w + 2).choose 3 : ℝ) / (w : ℝ) ^ 3 = 1 / 6 + 1 / (2 * w) + 1 / (3 * (w : ℝ) ^ 2) := by
  have hw' : (w : ℝ) ≠ 0 := by positivity
  have hc : ((w + 2).choose 3 : ℝ) = (w + 2 : ℝ) * (w + 1) * w / 6 := by
    have h : (w + 2).choose 3 * 6 = (w + 2) * (w + 1) * w := by
      have := Nat.choose_mul_factorial_mul_factorial (n := w + 2) (k := 3) (by omega)
      rw [show w + 2 - 3 = w - 1 by omega] at this
      rcases w with _ | w
      · omega
      · simp only [Nat.factorial, Nat.succ_eq_add_one, show w + 1 - 1 = w by omega] at this
        nlinarith [Nat.factorial_pos w]
    have h' : ((w + 2).choose 3 : ℝ) * 6 = (w + 2 : ℝ) * (w + 1) * w := by exact_mod_cast h
    linarith
  rw [hc]
  field_simp
  ring

/-- **The middle fraction.** For `b > 1`, `1/(1 + b^{a-h} + b^{h+d}) ≤ 1/b` unless
`a ≤ h ≤ -d`. -/
theorem middle_fraction_le_inv {b : ℝ} (hb : 1 < b) {a h d : ℤ} (hnot : ¬ (a ≤ h ∧ h ≤ -d)) :
    1 / (1 + b ^ (a - h) + b ^ (h + d)) ≤ 1 / b := by
  have hb0 : 0 < b := by linarith
  have h1 : 0 < b ^ (a - h) := zpow_pos hb0 _
  have h2 : 0 < b ^ (h + d) := zpow_pos hb0 _
  apply one_div_le_one_div_of_le hb0
  rcases not_and_or.mp hnot with hah | hhd
  · have : b ≤ b ^ (a - h) := by
      calc b = b ^ (1 : ℤ) := (zpow_one b).symm
        _ ≤ b ^ (a - h) := zpow_le_zpow_right₀ hb.le (by omega)
    linarith
  · have : b ≤ b ^ (h + d) := by
      calc b = b ^ (1 : ℤ) := (zpow_one b).symm
        _ ≤ b ^ (h + d) := zpow_le_zpow_right₀ hb.le (by omega)
    linarith

/-- **The final estimate of Proposition `prop:sharp`.** With `w = 2k + 1`, `b = w` and `n = w²`,
the excess `1/(2w) + 1/(3w²) + 1/b + 4k/n` over `1/6` is at most `7/(2w)`. -/
theorem excess_le {k : ℕ} :
    let w : ℝ := 2 * k + 1
    1 / (2 * w) + 1 / (3 * w ^ 2) + 1 / w + 4 * k / w ^ 2 ≤ 7 / (2 * w) := by
  intro w
  have hw : (1 : ℝ) ≤ w := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [w]; linarith
  have hw0 : 0 < w := by linarith
  have hk : 4 * (k : ℝ) = 2 * (w - 1) := by simp only [w]; ring
  rw [hk]
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity)
    (by positivity), div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀
    (by positivity) (by positivity)]
  nlinarith [hw, mul_pos hw0 hw0, pow_pos hw0 3, pow_pos hw0 4, pow_pos hw0 5, pow_pos hw0 6,
    pow_pos hw0 7]

end Papers.LowTotalDegree
