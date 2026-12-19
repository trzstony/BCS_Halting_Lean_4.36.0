module

public import Papers.LowTotalDegree.BCSHalting.EJKazhdanScalars
import Mathlib.Tactic

/-! Scalar estimates for Kassabov's two-coordinate valuation
argument and the subsequent row and column mass transfers. In
characteristic two, one constant-word involution for each coordinate
already bounds the constant-word mass, giving room in the published
relative displacement coefficient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovScalars

open EJKazhdanScalars

private theorem sqrt_sq_add_sq_le_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [Real.sqrt_le_left (add_nonneg ha hb)]
  nlinarith only [mul_nonneg ha hb]

/-- Finite valuation-cell estimates imply a stronger two-coordinate
bound than the coefficient used in EJ Appendix A, for three
generators. The hypotheses are exactly projection norms, not a
probability measure with hidden normalization. -/
theorem two_coordinate_mass (a b c d δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hA : a ≤ b + δ) (hC : c ≤ b + δ) (hD : d ≤ δ)
    (hAB : Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (c ^ 2 + d ^ 2) + Real.sqrt 3 * δ)
    (hCB : Real.sqrt (c ^ 2 + b ^ 2) ≤ Real.sqrt (a ^ 2 + d ^ 2) + Real.sqrt 3 * δ) :
    Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ≤ 16 * δ := by
  have hs : Real.sqrt 3 ≤ (2 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have he := mul_le_mul_of_nonneg_right hs hδ
  have h1 : Real.sqrt (a ^ 2 + b ^ 2) ≤ c + 3 * δ := by
    linarith only [hAB, sqrt_sq_add_sq_le_add c d hc hd, he, hD]
  have h2 : Real.sqrt (c ^ 2 + b ^ 2) ≤ a + 3 * δ := by
    linarith only [hCB, sqrt_sq_add_sq_le_add a d ha hd, he, hD]
  have h1' := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rw [Real.sq_sqrt (by positivity)] at h1' h2'
  have hB : b ≤ 8 * δ := by
    by_contra! h
    have hMul := mul_le_mul_of_nonneg_right (add_le_add hA hC) hδ
    have hbδ : 0 < b - 8 * δ := sub_pos.mpr h
    have hPos : 0 < b + 2 * δ := by linarith
    have hProd := mul_pos hbδ hPos
    nlinarith only [h1', h2', hMul, hProd, sq_nonneg δ]
  have hA' : a ≤ 9 * δ := by linarith only [hA, hB]
  have hC' : c ≤ 9 * δ := by linarith only [hC, hB]
  have hSq := pow_le_pow_left₀ ha hA' 2
  have hSq' := pow_le_pow_left₀ hc hC' 2
  have hSqB := pow_le_pow_left₀ hb hB 2
  have hSqD := pow_le_pow_left₀ hd hD 2
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith only [hSq, hSq', hSqB, hSqD, sq_nonneg δ]


theorem first_rank_transfer (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : r ≤ a + b) :
    Real.sqrt (a ^ 2 + r ^ 2) ≤ Real.sqrt 2 * a + b := by
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have haa := mul_le_mul_of_nonneg_right hs (mul_nonneg ha hb)
  have hSq := pow_le_pow_left₀ hr h 2
  rw [Real.sqrt_le_left (by positivity)]
  have hSq' : (Real.sqrt 2 * a + b) ^ 2 =
      2 * a ^ 2 + 2 * (Real.sqrt 2 * (a * b)) + b ^ 2 := by
    have he : (Real.sqrt 2 * a) ^ 2 = 2 * a ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith only [he]
  rw [hSq']
  nlinarith only [haa, hSq]

theorem rank_sum_le (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Real.sqrt 2 * Real.sqrt p + Real.sqrt q ≤ Real.sqrt (3 * (p + q)) := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have hp' := Real.sq_sqrt hp
  have hq' := Real.sq_sqrt hq
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have he : (Real.sqrt 2 * Real.sqrt p) ^ 2 = 2 * p := by rw [mul_pow, hs, hp']
  have hg : (Real.sqrt p - Real.sqrt 2 * Real.sqrt q) ^ 2 ≥ 0 := sq_nonneg _
  have hh : (Real.sqrt 2 * Real.sqrt q) ^ 2 = 2 * q := by rw [mul_pow, hs, hq']
  nlinarith only [he, hg, hh, hp', hq']

/-- Combining the two rank lifts gives the published rectangular
relative movement coefficient, with the size bound p+q ≤ d. -/
theorem rectangular_budget (p q d : ℕ) (hd : p + q ≤ d) (a r s move δ : ℝ)
    (hδ : 0 ≤ δ) (hBase : a ≤ 16 * δ)
    (hRows : r ≤ Real.sqrt 2 * a + Real.sqrt p * δ)
    (hCols : s ≤ Real.sqrt 2 * r + Real.sqrt q * δ)
    (hMove : move ≤ 2 * s) :
    move ≤ relativeFactor d * δ := by
  have hS : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have he := mul_le_mul_of_nonneg_left hRows hS
  have he' : Real.sqrt 2 * (Real.sqrt 2 * a + Real.sqrt p * δ) =
      2 * a + (Real.sqrt 2 * Real.sqrt p) * δ := by
    rw [mul_add, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    ring
  rw [he'] at he
  have hPQ := rank_sum_le (p : ℝ) (q : ℝ) (by positivity) (by positivity)
  have hD : Real.sqrt (3 * ((p : ℝ) + q)) ≤ Real.sqrt (3 * d) := by
    have h : (p : ℝ) + q ≤ d := by exact_mod_cast hd
    exact Real.sqrt_le_sqrt (by linarith)
  have hPart := mul_le_mul_of_nonneg_right (hPQ.trans hD) hδ
  have h6 : (2 : ℝ) ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h6' := mul_le_mul_of_nonneg_right h6 hδ
  have h2' := mul_le_mul_of_nonneg_right h2 hδ
  unfold relativeFactor
  linarith only [hBase, he, hCols, hMove, hPart, h6', h2', hδ]

end Papers.LowTotalDegree.BCSHalting.EJKassabovScalars
