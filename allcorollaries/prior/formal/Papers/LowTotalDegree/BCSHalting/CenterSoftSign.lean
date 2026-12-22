module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! A one-sided Lipschitz approximation to the manuscript's majority
sign. It is exactly +1 at zero, decreases as the cutoff gets sharper,
and its involution defect is bounded by its decrease under doubling. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterSoftSign

def soft (k x : ℝ) : ℝ := max (-1) (min 1 (1 + k * x))

theorem soft_abs (k x : ℝ) : |soft k x| ≤ 1 := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem soft_one_of_nonneg {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) : soft k x = 1 := by
  unfold soft
  rw [min_eq_left (by linarith [mul_nonneg hk hx]), max_eq_right (by norm_num)]

theorem soft_neg_one_of_mul_le {k x : ℝ} (hx : k * x ≤ -2) : soft k x = -1 := by
  unfold soft
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem soft_lipschitz {k : ℝ} (hk : 0 ≤ k) (x y : ℝ) :
    |soft k x - soft k y| ≤ k * |x - y| := by
  unfold soft
  have hM := abs_max_sub_max_le_max (-1 : ℝ) (min 1 (1 + k * x)) (-1) (min 1 (1 + k * y))
  have hI := abs_min_sub_min_le_max (1 : ℝ) (1 + k * x) 1 (1 + k * y)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg
    (min 1 (1 + k * x) - min 1 (1 + k * y)))] at hM
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hI
  refine hM.trans (hI.trans_eq ?_)
  rw [show 1 + k * x - (1 + k * y) = k * (x - y) by ring, abs_mul, abs_of_nonneg hk]

theorem soft_antitone {k l : ℝ} (hk : 0 ≤ k) (hkl : k ≤ l) (x : ℝ) :
    soft l x ≤ soft k x := by
  by_cases hx : 0 ≤ x
  · rw [soft_one_of_nonneg (hk.trans hkl) hx, soft_one_of_nonneg hk hx]
  · unfold soft
    apply max_le_max_left
    apply min_le_min_left
    exact add_le_add_right (mul_le_mul_of_nonpos_right hkl (le_of_not_ge hx)) _

theorem soft_gap_sq {k l : ℝ} (hk : 0 ≤ k) (hkl : k ≤ l) (x : ℝ) :
    (soft k x - soft l x) ^ 2 ≤ 2 * (soft k x - soft l x) := by
  have h0 : 0 ≤ soft k x - soft l x := sub_nonneg.mpr (soft_antitone hk hkl x)
  have h1 := (abs_le.mp (soft_abs k x)).2
  have h2 := (abs_le.mp (soft_abs l x)).1
  have h3 : soft k x - soft l x ≤ 2 := by linarith
  rw [pow_two, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left h3 h0

theorem soft_defect_nonneg (k x : ℝ) : 0 ≤ 1 - soft k x ^ 2 := by
  have h := (sq_le_sq₀ (abs_nonneg (soft k x)) (by norm_num : 0 ≤ (1 : ℝ))).2
    (soft_abs k x)
  rw [sq_abs, one_pow] at h
  exact sub_nonneg.mpr h

theorem soft_defect_le_double {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    1 - soft k x ^ 2 ≤ 2 * (soft k x - soft (2 * k) x) := by
  by_cases hx : 0 ≤ x
  · rw [soft_one_of_nonneg hk hx, soft_one_of_nonneg (by positivity) hx]
    norm_num
  have h1 : 1 + k * x ≤ 1 := by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hk (le_of_not_ge hx)]
  have h2 : 1 + (2 * k) * x ≤ 1 := by nlinarith only [h1]
  by_cases hlo : 1 + k * x ≤ -1
  · rw [soft_neg_one_of_mul_le (by linarith only [hlo]),
      soft_neg_one_of_mul_le (by nlinarith only [hlo])]
    norm_num
  by_cases hmid : 0 ≤ 1 + k * x
  · have hTwoLo : -1 ≤ 1 + (2 * k) * x := by nlinarith only [hmid]
    unfold soft
    rw [min_eq_right h1, max_eq_right (le_of_not_ge hlo),
      min_eq_right h2, max_eq_right hTwoLo]
    nlinarith only [sq_nonneg (k * x)]
  · have hTwoLo : 1 + (2 * k) * x ≤ -1 := by nlinarith only [le_of_not_ge hmid]
    unfold soft
    rw [min_eq_right h1, max_eq_right (le_of_not_ge hlo),
      min_eq_right h2, max_eq_left hTwoLo]
    nlinarith only [sq_nonneg (k * x + 2)]

theorem soft_eq_sign_on_strong {k x : ℝ} (hk : 3 ≤ k) (hx : 9 / 10 ≤ |x|) :
    soft k x = if 0 ≤ x then 1 else -1 := by
  by_cases hx0 : 0 ≤ x
  · rw [ite_eq_left hx0, soft_one_of_nonneg (by linarith) hx0]
  · rw [ite_eq_right hx0]
    apply soft_neg_one_of_mul_le
    rw [abs_of_neg (lt_of_not_ge hx0)] at hx
    have h := mul_le_mul_of_nonpos_right hk (le_of_not_ge hx0)
    linarith

end Papers.LowTotalDegree.BCSHalting.CenterSoftSign
