module

public import Papers.LowTotalDegree.BCSHalting.EnsembleConstants
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

theorem fresh_cost_square {s s' J e : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (he : 0 ≤ e) (hJ : 0 ≤ J) (hj : s / 4 - 5 * √(s * e) ≤ J)
    (h : √s' ≤ √(s - J) + 2 * √(2 * e)) :
    s' ≤ 3 * s / 4 + 11 * √(s * e) + 8 * e := by
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have hmin : max (s - J) 0 ≤ 3 * s / 4 + 5 * √(s * e) :=
    max_le (by linarith) (by positivity)
  have hroot := Real.sqrt_le_sqrt (sub_le_self s hJ)
  have ht := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (2 * e))
  have ht' : √(s - J) * √(2 * e) ≤ √2 * √(s * e) := by
    rw [Real.sqrt_mul hs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at *
    exact ht.trans_eq (by ring)
  have hc : 4 * √(2 : ℝ) ≤ 6 := by
    nlinarith only [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ht'' := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (s * e))
  have hright :
      (√(s - J) + 2 * √(2 * e)) ^ 2 =
        max (s - J) 0 + 4 * (√(s - J) * √(2 * e)) + 8 * e := by
    calc
      _ = √(s - J) ^ 2 + 4 * (√(s - J) * √(2 * e)) + 4 * √(2 * e) ^ 2 := by ring
      _ = _ := by
        rw [Real.sq_sqrt', Real.sq_sqrt (by positivity : 0 ≤ 2 * e)]
        ring
  rw [Real.sq_sqrt hs', hright] at hsq
  linarith only [hsq, hmin, ht', ht'']

theorem fresh_lost_square {s lost e : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ lost)
    (he : 0 ≤ e) (h : √lost ≤ √s + √(2 * e)) :
    lost ≤ s + 3 * √(s * e) + 2 * e := by
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have hc : 2 * √(2 : ℝ) ≤ 3 := by
    nlinarith only [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ht := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (s * e))
  have hright : (√s + √(2 * e)) ^ 2 = s + (2 * √(2 : ℝ)) * √(s * e) + 2 * e := by
    calc
      _ = √s ^ 2 + 2 * √s * √(2 * e) + √(2 * e) ^ 2 := by ring
      _ = _ := by
        rw [Real.sq_sqrt hs, Real.sq_sqrt (by positivity : 0 ≤ 2 * e),
          Real.sqrt_mul hs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
  rw [Real.sq_sqrt hl, hright] at hsq
  linarith only [hsq, ht]

end Papers.LowTotalDegree.BCSHalting
