module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Numerical bounds in the tensor-code appendix (the constants in the variation,
rank-one overlap, and optimization arguments). -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Real

/-- The exact additive term in the grid variation estimate, before absorbing it
into `20 √ε`. -/
theorem variation_error {m α d e ε θ : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ α)
    (ha1 : α ≤ 1)
    (henergy : m * e ≤ 2 * ε) (hpair : θ ≤ 2 * √ε) :
    √m * (√(2 * α) * (√d + 2 * √(2 * e)) + 4 * √e) + 4 * θ ≤
      √(2 * m * α * d) + 20 * √ε := by
  have hsα : √α ≤ 1 := by
    simpa only [sqrt_one] using sqrt_le_sqrt ha1
  have hprod : √(2 * α) * (2 * √(2 * e)) = 4 * √α * √e := by
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) α, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) e]
    have h2 : √(2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
    linear_combination 2 * √α * √e * h2
  have haxis : √m * (√(2 * α) * (√d + 2 * √(2 * e)) + 4 * √e) ≤
      √(2 * m * α * d) + 8 * √(m * e) := by
    rw [show 2 * m * α * d = m * ((2 * α) * d) by ring,
      sqrt_mul hm, sqrt_mul (by positivity : 0 ≤ 2 * α), sqrt_mul hm]
    simp only [mul_add, hprod]
    have h := mul_le_mul_of_nonneg_right hsα (sqrt_nonneg e)
    nlinarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg m)]
  have hs : √(m * e) ≤ (3 / 2 : ℝ) * √ε := by
    apply (sqrt_le_sqrt henergy).trans
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by
      by_contra! hx
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] : √(2 : ℝ) ≤ 3 / 2) (sqrt_nonneg ε)
  linarith

/-- The rank-one disagreement mass from the variation estimate, at the exact
agreement threshold stated in the appendix. -/
theorem rank_one_exclusive_error {m α s ε L : ℝ}
    (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (hsmall : 64 * m * α ≤ 1)
    (hL : L ≤ (√(4 * m * α * s) + 20 * √ε) ^ 2) :
    L ≤ s / 16 + 10 * √(s * ε) + 400 * ε := by
  have h : 4 * m * α * s ≤ (1 / 16) * s := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall hs]
  have hsq : √(4 * m * α * s) ≤ (1 / 4) * √s := by
    refine (sqrt_le_sqrt h).trans_eq ?_
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    norm_num
  have hn : 0 ≤ √(4 * m * α * s) + 20 * √ε := by positivity
  refine hL.trans (((sq_le_sq₀ hn (show 0 ≤ (1 / 4 : ℝ) * √s + 20 * √ε by positivity)).2
    (by linarith)).trans ?_)
  rw [sqrt_mul hs]
  nlinarith [sq_sqrt hs, sq_sqrt hε]

/-- Control the mass of errors in one slot but not both slots. -/
theorem one_slot_error {s sp J θ L ε : ℝ}
    (hs : 0 ≤ s) (hsp : 0 ≤ sp) (hε : 0 ≤ ε)
    (hr : √sp ≤ √s + 4 * √ε) (hθ : θ ≤ 2 * √ε)
    (hL : L ≤ s / 16 + 10 * √(s * ε) + 400 * ε)
    (hj : sp - J ≤ sp / 2 + θ * (2 * √sp + √s) + s / 8 + L) :
    sp - J ≤ 11 * s / 16 + 20 * √(s * ε) + 424 * ε := by
  have hsp' : sp ≤ (√s + 4 * √ε) ^ 2 := by
    rw [← sq_sqrt hsp]
    exact (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).2 hr
  have htheta : θ * (2 * √sp + √s) ≤ (2 * √ε) * (3 * √s + 8 * √ε) := by
    refine (mul_le_mul_of_nonneg_right hθ (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [sqrt_mul hs] at hL ⊢
  nlinarith [sq_sqrt hs, sq_sqrt hε]

/-- Squaring the reweighted ensemble bound, retaining the appendix coefficients. -/
theorem boosting_error {s sp J s' ε : ℝ}
    (hs : 0 ≤ s) (hs' : 0 ≤ s') (hε : 0 ≤ ε)
    (hJ : 0 ≤ J) (hrem : 0 ≤ sp - J)
    (hr : √sp ≤ √s + 4 * √ε)
    (hj : sp - J ≤ 11 * s / 16 + 20 * √(s * ε) + 424 * ε)
    (hboost : √s' ≤ √(sp - J) + 10 * √ε) :
    s' ≤ 11 * s / 16 + 40 * √(s * ε) + 604 * ε := by
  have hcheck : s' ≤ (√(sp - J) + 10 * √ε) ^ 2 := by
    rw [← sq_sqrt hs']
    exact (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).2 hboost
  have hupper : √(sp - J) ≤ √s + 4 * √ε :=
    (sqrt_le_sqrt (sub_le_self sp hJ)).trans hr
  have hmul := mul_le_mul_of_nonneg_right hupper (sqrt_nonneg ε)
  rw [sqrt_mul hs] at hj ⊢
  nlinarith [sq_sqrt hrem, sq_sqrt hε]

/-- The original cost-minimizer is compared to the feasible reweighted ensemble. -/
theorem optimal_cost_bound {s s' h h' e ε : ℝ}
    (hs : 0 ≤ s) (hε : 0 ≤ ε) (heε : e ≤ 2 * ε)
    (hboost : s' ≤ 11 * s / 16 + 40 * √(s * ε) + 604 * ε)
    (habst : h' - h ≤ (√s + √(2 * e)) ^ 2 + 116 * √(s * e))
    (hopt : s ≤ s' + (h' - h) / 8) :
    s ≤ 13 * s / 16 + 62 * √(s * ε) + 605 * ε := by
  have he' : √(2 * e) ≤ 2 * √ε := by
    refine (sqrt_le_sqrt (show 2 * e ≤ 4 * ε by linarith)).trans_eq ?_
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have he'' : √e ≤ (17 / 12 : ℝ) * √ε := by
    apply (sqrt_le_sqrt heε).trans
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by
      by_contra! hx
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] : √(2 : ℝ) ≤ 17 / 12) (sqrt_nonneg ε)
  have hsq := (sq_le_sq₀ (show 0 ≤ √s + √(2 * e) by positivity)
    (show 0 ≤ √s + 2 * √ε by positivity)).2
    (by linarith)
  have hmul := mul_le_mul_of_nonneg_left he'' (sqrt_nonneg s)
  rw [sqrt_mul hs] at hboost ⊢
  rw [sqrt_mul hs] at habst
  nlinarith [sq_sqrt hs, sq_sqrt hε, mul_nonneg (sqrt_nonneg s) (sqrt_nonneg ε)]

/-- Solving the manuscript's final quadratic gives the asserted `400² ε`. -/
theorem optimum_error {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (h : s ≤ 13 * s / 16 + 62 * √(s * ε) + 605 * ε) :
    s ≤ 400 ^ 2 * ε := by
  by_contra! hn
  have hroot : 400 * √ε < √s := by
    by_contra! hh
    have hsq := (sq_le_sq₀ (sqrt_nonneg s) (show 0 ≤ 400 * √ε by positivity)).2 hh
    nlinarith [sq_sqrt hs, sq_sqrt hε]
  have hmul := mul_le_mul_of_nonneg_right hroot.le (sqrt_nonneg s)
  have he : ε ≤ s / 400 ^ 2 := by linarith
  rw [sqrt_mul hs] at h
  have hspos : 0 < s := lt_of_le_of_lt (by positivity) hn
  nlinarith [sq_sqrt hs]

/-- Final bounds for residual abstention and total table prediction error. -/
theorem residual_and_table_error {s d e h ε : ℝ} (_hs : 0 ≤ s) (hd : 0 ≤ d)
    (hε : 0 ≤ ε) (heε : e ≤ 2 * ε) (hopt : s ≤ 400 ^ 2 * ε)
    (hdz : √d ≤ √e + 25 * √s) (hres : h ≤ 2 ^ 102 * (d + ε)) :
    h ≤ 2 ^ 129 * ε ∧ s + h ≤ 2 ^ 130 * ε := by
  have hrs : √s ≤ 400 * √ε := by
    refine (sqrt_le_sqrt hopt).trans_eq ?_
    rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 400 ^ 2), sqrt_sq (by norm_num)]
  have hre : √e ≤ 2 * √ε := by
    refine (sqrt_le_sqrt (show e ≤ 4 * ε by linarith)).trans_eq ?_
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hrd : √d ≤ 10002 * √ε := by linarith
  have hdd := (sq_le_sq₀ (sqrt_nonneg d) (show 0 ≤ 10002 * √ε by positivity)).2 hrd
  have hbound : d + ε ≤ 2 ^ 27 * ε := by nlinarith [sq_sqrt hd, sq_sqrt hε]
  have hh := hres.trans (mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ 2 ^ 102))
  constructor <;> linarith


/-- Scalar end of the compressed two-point replacement. Its operator premise
is that the two replacements cost at most twice the sum of the two local
error norms and the commutator cost on one side. -/
theorem compressed_m3_budget {m α d dz ε θ b₀ r : ℝ}
    (hd : 0 ≤ d) (hsmall : 64 * m * α ≤ 1)
    (hθ : θ ≤ 2 * √ε) (hb : b₀ ≤ θ + 2 * √dz)
    (hr : r ≤ √(2 * m * α * d) + 20 * √ε + 2 * (2 * b₀ + 2 * √(2 * dz))) :
    r ≤ √(d / 2) + 28 * √ε + 14 * √dz := by
  have h1 : 2 * m * α * d ≤ d / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall hd]
  have h2 : √(2 * dz) ≤ (3 / 2 : ℝ) * √dz := by
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3 / 2)).2 (by norm_num))
      (sqrt_nonneg dz)
  have := sqrt_le_sqrt h1
  linarith

/-- Rescaling a residual with mass h proves both hypotheses of the manuscript's
M3-based one-vector criterion, including its exact threshold and slack. -/
theorem normalized_m3_budget {d ε h : ℝ} (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hh : 0 < h) (hsmall : d + ε ≤ ((2 : ℝ) ^ 102)⁻¹ * h) :
    d / h ≤ ((2 : ℝ) ^ 96)⁻¹ ∧
      28 * √(ε / h) + 14 * √(d / h) ≤ 14 * ((2 : ℝ) ^ 48)⁻¹ := by
  have hd' : d / h ≤ ((2 : ℝ) ^ 102)⁻¹ :=
    (div_le_iff₀ hh).2 ((le_add_of_nonneg_right hε).trans hsmall)
  have hε' : ε / h ≤ ((2 : ℝ) ^ 102)⁻¹ :=
    (div_le_iff₀ hh).2 ((le_add_of_nonneg_left hd).trans hsmall)
  refine ⟨hd'.trans (by norm_num), ?_⟩
  have hroot : √(((2 : ℝ) ^ 102)⁻¹) = ((2 : ℝ) ^ 51)⁻¹ := by
    rw [show ((2 : ℝ) ^ 102)⁻¹ = (((2 : ℝ) ^ 51)⁻¹) ^ 2 by norm_num,
      sqrt_sq (by positivity)]
  have hrd := sqrt_le_sqrt hd'
  have hrε := sqrt_le_sqrt hε'
  rw [hroot] at hrd hrε
  norm_num at hrd hrε ⊢
  linarith

end Papers.LowTotalDegree.Grid
