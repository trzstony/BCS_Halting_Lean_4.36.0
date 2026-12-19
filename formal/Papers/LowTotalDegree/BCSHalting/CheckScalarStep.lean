module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Sharp numerical consequences for the proof of (m6), the manuscript's
one-step recurrence. These lemmas isolate the operator norm comparisons;
their hypotheses must be supplied by the matrix arguments. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

theorem defect_m6 {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t)
    (h : Real.sqrt t ≤ Real.sqrt (d / 2) + 14 * (1 / 4096 : ℝ) ^ 4 +
      4 * (1 / 4096 : ℝ) ^ 2) :
    t ≤ (3 / 4 : ℝ) * d + 75 * (1 / 4096 : ℝ) ^ 4 := by
  have hl : Real.sqrt t ≤ Real.sqrt (d / 2) + 5 * (1 / 4096 : ℝ) ^ 2 := by
    linarith only [h]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg t) hl 2
  rw [Real.sq_sqrt ht] at hsq
  nlinarith only [hsq, Real.sq_sqrt (show 0 ≤ d / 2 by positivity),
    sq_nonneg (Real.sqrt (d / 2) - 10 * (1 / 4096 : ℝ) ^ 2)]

theorem mass_m6 {d m m' : ℝ} (hd : 0 ≤ d)
    (h : m - 8 * (1 / 4096 : ℝ) ^ 4 -
      (Real.sqrt d + 4 * (1 / 4096 : ℝ) ^ 2) ^ 2 ≤ m') :
    m - 2 * d - 40 * (1 / 4096 : ℝ) ^ 4 ≤ m' := by
  nlinarith only [h, Real.sq_sqrt hd, sq_nonneg (Real.sqrt d - 4 * (1 / 4096 : ℝ) ^ 2)]

theorem check_removal_margin :
    Real.sqrt (1 / 4096 : ℝ) + 1 / 4096 + Real.sqrt (13 * 160 : ℝ) * (1 / 4096)
      + 4 * 160 * (1 / 4096 : ℝ) ^ 2 < 3 / 100 := by
  have h1 : Real.sqrt (1 / 4096 : ℝ) = 1 / 64 := by
    rw [show (1 / 4096 : ℝ) = (1 / 64 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 64)]
  have h2 : Real.sqrt (13 * 160 : ℝ) ≤ 46 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 46)]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [h1]
  calc
    _ ≤ 1 / 64 + 1 / 4096 + 46 * (1 / 4096 : ℝ) + 4 * 160 * (1 / 4096 : ℝ) ^ 2 := by
      gcongr
    _ < _ := by norm_num

end Papers.LowTotalDegree.BCSHalting
