module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Shared-seed and verifier-fiber averaging use scalar scores. A proof-local
dilation or legalization is never selected as a measurable integrand. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonAveraging

open Finset MeasureTheory
open scoped BigOperators

variable {I : Type} [Fintype I]

noncomputable def avg (p x : I → ℝ) : ℝ := ∑ i, p i * x i

theorem avg_sq_le (p x : I → ℝ) (hp : ∀ i, 0 ≤ p i) (h₁ : ∑ i, p i = 1) :
    avg p x ^ 2 ≤ avg p (fun i => x i ^ 2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (f := p) (g := fun i => p i * x i ^ 2) (r := fun i => p i * x i)
    (fun i _ => hp i) (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    (fun i _ => by ring_nf; exact le_rfl)
  simpa only [avg, h₁, one_mul] using h

/-- Average both comparison inequalities over the exact outer finite law.
Only a common bound on the underlying game value is used. -/
theorem finite_average (p ζ u : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h₁ : ∑ i, p i = 1) (τ : ℝ)
    (hu : ∀ i, u i = 1 - 2 * ζ i)
    (hl : ∀ i, 1 - τ ≤ (10 + 4 * Real.sqrt 3) * ζ i)
    (hq : ∀ i, 2455 * (u i) ^ 2 + 3267 * u i - 4378 ≤ 1920 * τ) :
    avg p u = 1 - 2 * avg p ζ ∧
    1 - τ ≤ (10 + 4 * Real.sqrt 3) * avg p ζ ∧
    2455 * (avg p u) ^ 2 + 3267 * avg p u - 4378 ≤ 1920 * τ := by
  have hline := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hl i) (hp i)
  have hquad := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hq i) (hp i)
  have hsv := avg_sq_le p u hp h₁
  have hlin (i) : p i * ((10 + 4 * Real.sqrt 3) * ζ i) =
      (10 + 4 * Real.sqrt 3) * (p i * ζ i) := by ring
  have hquad' (i) : p i * (2455 * (u i) ^ 2 + 3267 * u i - 4378) =
      2455 * (p i * (u i) ^ 2) + 3267 * (p i * u i) - 4378 * p i := by ring
  have hrel (i) : p i * u i = p i - 2 * (p i * ζ i) := by rw [hu]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [avg, hrel, sum_sub_distrib, ← mul_sum, h₁]
  · simpa only [hlin, ← sum_mul, ← mul_sum, h₁, one_mul, avg] using hline
  · simp only [hquad', sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
      h₁, one_mul, mul_one] at hquad
    unfold avg at hsv ⊢
    linarith only [hquad, hsv]

omit [Fintype I] in
/-- Averaging an upper bound over a probability law requires only integrability
of the original score, not measurability of witnesses local to the proof. -/
theorem integral_score_le {S : Type} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] (score : S → ℝ) (hscore : Integrable score μ) (C : ℝ)
    (hbound : ∀ᵐ s ∂μ, score s ≤ C) :
    (∫ s, score s ∂μ) ≤ C := by
  have h := integral_mono_ae hscore (integrable_const C) hbound
  simpa using h

end Papers.LowTotalDegree.BCSHalting.ComparisonAveraging
