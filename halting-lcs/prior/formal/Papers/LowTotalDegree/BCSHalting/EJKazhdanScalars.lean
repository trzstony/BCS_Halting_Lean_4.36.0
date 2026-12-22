module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The scalar end of EJ Claim 5.7 and the exact diagonal constant
in equation (6.2). The weaker rational upper bound 10/7 on √2
still yields enough codistance margin for the published 3/8. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKazhdanScalars

/-- If the graph estimates of Claim 5.7 have been established, then
the normalized codistance is at most 12/13. This is strong enough
for the published 3/8 bound on the vertex-group Kazhdan constant. -/
theorem codistance_bound (N E r a c : ℝ) (ha : 0 ≤ a)
    (hLocal : r ≤ 4 * E - (2 - Real.sqrt 2) * a - 4 * c)
    (hTriangle : E ≤ 3 * a + 5 * c)
    (hSpectral : E ≤ N / 4)
    (hFixed : (N - r) / 8 ≤ c) :
    r ≤ 12 / 13 * N := by
  have hSqrt : Real.sqrt 2 ≤ 10 / 7 := by
    apply le_of_not_gt
    intro h
    have hh := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 10 / 7) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hh
    norm_num at hh
  have hm := mul_le_mul_of_nonneg_right hSqrt ha
  linarith only [hm, hLocal, hTriangle, hSpectral, hFixed]

theorem vertex_constant_lower : (3 / 8 : ℝ) ≤ Real.sqrt (2 / 13) := by
  apply le_of_not_gt
  intro h
  have hh := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 13)] at hh
  norm_num at hh

/-- Relative displacement factor for the six generalized elementary
blocks in Proposition 6.1, specialized to three ring generators. -/
def relativeFactor (d : ℕ) : ℝ :=
  12 * Real.sqrt 6 + 2 * Real.sqrt (3 * d) + 36 * Real.sqrt 2

/-- The exact constant used in the manuscript (EJ equation (6.2)). -/
def diagonalConstant (d : ℕ) : ℝ := 1 / (8 * relativeFactor d)

theorem relativeFactor_pos (d : ℕ) : 0 < relativeFactor d := by
  have h : 0 < Real.sqrt (6 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have h1 : 0 ≤ Real.sqrt (3 * (d : ℝ)) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  unfold relativeFactor
  linarith

theorem diagonalConstant_pos (d : ℕ) : 0 < diagonalConstant d :=
  one_div_pos.mpr (mul_pos (by norm_num) (relativeFactor_pos d))

theorem relativeFactor_eq_kassabov (d : ℕ) :
    relativeFactor d = 2 * (6 * Real.sqrt 2 * (Real.sqrt 3 + 3) + Real.sqrt (3 * d)) := by
  unfold relativeFactor
  have h : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h]
  ring

theorem diagonalConstant_rank_bound (d : ℕ) (hd : 3 ≤ d) :
    (1 / 1000 : ℝ) / Real.sqrt d ≤ diagonalConstant d := by
  have hdS : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  have ha : Real.sqrt 6 ≤ (5 / 2 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hb : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hc : Real.sqrt 3 ≤ (7 / 4 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast (show 1 ≤ d by omega)
  unfold diagonalConstant relativeFactor
  have hF : 0 < 8 * relativeFactor d := mul_pos (by norm_num) (relativeFactor_pos d)
  unfold relativeFactor at hF
  apply (div_le_div_iff₀ hdS hF).2
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hh := mul_le_mul_of_nonneg_right hc hdS.le
  linarith only [ha, hb, hh, h1]

end Papers.LowTotalDegree.BCSHalting.EJKazhdanScalars
