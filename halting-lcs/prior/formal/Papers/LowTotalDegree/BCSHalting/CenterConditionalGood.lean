module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterMarginEvent
import Mathlib.Tactic

/-! On the complement of both spectral exceptions, the actual
conditional prediction has the corrected sign and magnitude at least
0.8. The statement already holds for the finite soft-mask approximants. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterConditionalGood

open CenterSoftSign CenterWeakMask TracialCenterMarginEvent

def goodCoeff (k m n : ℝ) : ℝ :=
  (1 - softMask k m) * (1 - marginCoeff k (1 / 20) ((m - n) / 2))

theorem good_nonneg (k m n : ℝ) : 0 ≤ goodCoeff k m n := by
  unfold goodCoeff softMask marginCoeff
  apply mul_nonneg
  · linarith only [(abs_le.mp (soft_abs k (weakTransform m))).2]
  · linarith only [(abs_le.mp (soft_abs k (|(m - n) / 2| - 1 / 20))).2]

theorem good_lower {k : ℝ} (hk : 3 ≤ k) (m n : ℝ) :
    (8 / 10 : ℝ) * goodCoeff k m n ≤ goodCoeff k m n * soft k m * n := by
  by_cases hzero : goodCoeff k m n = 0
  · simp [hzero]
  have hmStrong : (9 / 10 : ℝ) < |m| := by
    by_contra h
    have hm : 0 ≤ weakTransform m := by
      unfold weakTransform
      exact sub_nonneg.mpr (le_of_not_gt h)
    have hOne : softMask k m = 1 := by
      rw [softMask, soft_one_of_nonneg (by linarith) hm]
      norm_num
    exact hzero (by unfold goodCoeff; rw [hOne, sub_self, zero_mul])
  have hnClose : |m - n| < 1 / 10 := by
    by_contra h
    have hn : 0 ≤ |(m - n) / 2| - 1 / 20 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [le_of_not_gt h]
    have hOne : marginCoeff k (1 / 20) ((m - n) / 2) = 1 := by
      rw [marginCoeff, soft_one_of_nonneg (by linarith) hn]
      norm_num
    exact hzero (by unfold goodCoeff; rw [hOne, sub_self, mul_zero])
  have hs := soft_eq_sign_on_strong hk hmStrong.le
  have hg := good_nonneg k m n
  rw [mul_assoc, mul_comm (8 / 10 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hg
  rw [hs]
  obtain ⟨hnL, hnR⟩ := abs_lt.mp hnClose
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left hm, one_mul]
    rw [abs_of_nonneg hm] at hmStrong
    linarith only [hmStrong, hnR]
  · rw [ite_eq_right hm, neg_one_mul]
    rw [abs_of_neg (lt_of_not_ge hm)] at hmStrong
    linarith only [hmStrong, hnL]

end Papers.LowTotalDegree.BCSHalting.CenterConditionalGood
