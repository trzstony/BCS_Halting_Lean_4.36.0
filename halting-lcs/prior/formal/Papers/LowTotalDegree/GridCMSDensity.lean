module

public import Papers.LowTotalDegree.GridCMSConstant
import Mathlib.Tactic

/-! Normalize the integer degree-counting cover estimate with exactly
the same uniform hyperplane law used in the manuscript. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

set_option maxHeartbeats 400000 in
-- Carry the integer distance through the relative-density change of units.
theorem cms_cover_density {m : ℕ} (hm : 3 ≤ m)
    {n d L deg T : ℝ} (hn : 0 < n) (hd : 0 ≤ d)
    (hheavy : L * ((m : ℝ) - 2) * d ≤ 2 * deg)
    (hcount : deg * (d / n) ^ (m - 2) ≤ 2 * (((m : ℝ) - 1) * n) * T) :
    (((m : ℝ) - 2) / (4 * ((m : ℝ) - 1))) *
      (d / n) ^ (m - 1) * (L / ((m : ℝ) * n)) ≤ T / ((m : ℝ) * n) := by
  have hm₃ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by linarith
  have hm₁ : 0 < (m : ℝ) - 1 := by linarith
  let τ := d / n
  have hτ : 0 ≤ τ := div_nonneg hd hn.le
  have hadd : m - 1 = (m - 2) + 1 := by omega
  have hpow : τ ^ (m - 1) = τ ^ (m - 2) * τ := by rw [hadd, pow_succ]
  have hτeq : τ * n = d := div_mul_cancel₀ d hn.ne'
  change deg * τ ^ (m - 2) ≤ _ at hcount
  have hb : ((m : ℝ) - 2) * τ ^ (m - 1) * L * n ≤ (4 * ((m : ℝ) - 1) * T) * n := calc
    _ = (L * ((m : ℝ) - 2) * d) * τ ^ (m - 2) := by
      rw [hpow, ← hτeq]
      ring
    _ ≤ (2 * deg) * τ ^ (m - 2) := mul_le_mul_of_nonneg_right hheavy (by positivity)
    _ ≤ _ := by nlinarith only [hcount]
  have hc := le_of_mul_le_mul_right hb hn
  have hz : (((m : ℝ) - 2) / (4 * ((m : ℝ) - 1))) * τ ^ (m - 1) * L ≤ T := by
    calc
      _ = (((m : ℝ) - 2) * τ ^ (m - 1) * L) / (4 * ((m : ℝ) - 1)) := by ring
      _ ≤ _ := (div_le_iff₀ (show 0 < 4 * ((m : ℝ) - 1) by positivity)).2
        (by simpa [mul_comm] using hc)
  have ht := div_le_div_of_nonneg_right hz (show 0 ≤ (m : ℝ) * n by positivity)
  simpa only [mul_div_assoc] using ht

theorem cms_small_cover_count {m n d L : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h : L / (m * n) < ((m - 1) / m) * (d / n)) : L < (m - 1) * d := by
  have hm₀ : m ≠ 0 := hm.ne'
  have hn₀ : n ≠ 0 := hn.ne'
  apply (div_lt_iff₀ (mul_pos hm hn)).mp at h
  have he : ((m - 1) / m) * (d / n) * (m * n) = (m - 1) * d := by field_simp
  simpa only [he] using h

end Papers.LowTotalDegree.Grid
