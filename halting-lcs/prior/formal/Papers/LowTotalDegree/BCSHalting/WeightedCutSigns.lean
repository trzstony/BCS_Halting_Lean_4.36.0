module
public import CslibFrontier.Probability.BitString.Rademacher
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Randomized smoothing estimates with no penalty for the number of
disjoint sets. The pointwise estimate is used for every sign choice. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedCutSigns
open scoped BigOperators
open Finset Cslib.BitString

theorem root_mean_sq_add {J : Type} [Fintype J] [Nonempty J]
    (a : J → ℝ) (β : ℝ) (hb : 0 ≤ β) :
    (𝔼 j, (a j + β) ^ 2) ≤ (Real.sqrt (𝔼 j, a j ^ 2) + β) ^ 2 := by
  have hCS := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ a (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Fintype.expect_const] at hCS
  have hroot : (𝔼 j, a j) ≤ Real.sqrt (𝔼 j, a j ^ 2) := Real.le_sqrt_of_sq_le hCS
  have hpos : 0 ≤ (𝔼 j, a j ^ 2) := Finset.expect_nonneg (fun j _ => sq_nonneg (a j))
  have he (j : J) : (a j + β) ^ 2 = a j ^ 2 + (2 * β) * a j + β ^ 2 := by ring
  simp_rw [he, Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
  have hm := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2 * β by positivity)
  nlinarith only [hm, Real.sq_sqrt hpos]

theorem signedNorm_bound {K H E : Type} [Fintype K] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : K → H) (e : K → E) (β : ℝ) (hb : 0 ≤ β)
    (h : ∀ σ : K → Bool,
      ‖∑ k, signVal (σ k) • r k‖ ≤ ‖∑ k, signVal (σ k) • e k‖ + β) :
    Real.sqrt (∑ k, ‖r k‖ ^ 2) ≤ Real.sqrt (∑ k, ‖e k‖ ^ 2) + β := by
  classical
  let a (σ : K → Bool) : ℝ := ‖∑ k, signVal (σ k) • e k‖
  have hle : (𝔼 σ : K → Bool, ‖∑ k, signVal (σ k) • r k‖ ^ 2) ≤
      𝔼 σ : K → Bool, (a σ + β) ^ 2 :=
    Finset.expect_le_expect fun σ _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h σ) 2
  have hh := hle.trans (root_mean_sq_add a β hb)
  simp_rw [a, expect_norm_sum_signVal_smul_sq] at hh
  rw [Real.sqrt_le_iff]
  exact ⟨add_nonneg (Real.sqrt_nonneg _) hb, hh⟩

theorem first_exception_budget {K H E : Type} [Fintype K] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : K → H) (e : K → E) (b μ : K → ℝ) (α κ β : ℝ)
    (hα : 0 < α) (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hb : ∀ k, α * μ k ≤ b k)
    (he : ∀ k, ‖e k‖ ^ 2 = b k / κ)
    (hr : ∀ k, 4 * (b k / κ) ≤ ‖r k‖ ^ 2)
    (h : ∀ σ : K → Bool,
      ‖∑ k, signVal (σ k) • r k‖ ≤ ‖∑ k, signVal (σ k) • e k‖ + β) :
    (∑ k, μ k) ≤ κ * β ^ 2 / α := by
  have ht := signedNorm_bound r e β hβ h
  have h2 : 4 * (∑ k, ‖e k‖ ^ 2) ≤ ∑ k, ‖r k‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (he k) ▸ hr k
  have h4 := Real.sqrt_le_sqrt h2
  have hs4 : Real.sqrt 4 = (2 : ℝ) := by norm_num
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), hs4] at h4
  have hroot : Real.sqrt (∑ k, ‖e k‖ ^ 2) ≤ β := by linarith only [h4, ht]
  have hsum : (∑ k, ‖e k‖ ^ 2) ≤ β ^ 2 := (Real.sqrt_le_iff.mp hroot).2
  simp_rw [he, ← Finset.sum_div] at hsum
  have hmul := (div_le_iff₀ hκ).mp hsum
  have hbtotal := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hb k)
  rw [← Finset.mul_sum] at hbtotal
  apply (le_div_iff₀ hα).mpr
  nlinarith only [hbtotal, hmul]

theorem second_exception_budget {K H : Type} [Fintype K] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (r : K → H) (μ : K → ℝ) (α β : ℝ) (hα : 0 < α)
    (hr : ∀ k, α ^ 2 * μ k / 36 ≤ ‖r k‖ ^ 2)
    (h : ∀ σ : K → Bool, ‖∑ k, signVal (σ k) • r k‖ ^ 2 ≤ β ^ 2) :
    (∑ k, μ k) ≤ 36 * β ^ 2 / α ^ 2 := by
  classical
  have havg := Finset.expect_le_expect (s := Finset.univ)
    (fun σ (_ : σ ∈ Finset.univ) => h σ)
  rw [Fintype.expect_const, expect_norm_sum_signVal_smul_sq] at havg
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hr k)
  simp only [← Finset.sum_div, ← Finset.mul_sum] at hsum
  apply (le_div_iff₀ (sq_pos_of_pos hα)).mpr
  nlinarith only [hsum.trans havg]

end Papers.LowTotalDegree.BCSHalting.WeightedCutSigns
