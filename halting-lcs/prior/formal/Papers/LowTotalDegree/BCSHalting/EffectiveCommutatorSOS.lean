module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Finite numerical certificate transport for the effective commutator estimate.
The existence and search for a certificate are separate from evaluating it. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.EffectiveCommutatorSOS

open Complex Finset
open scoped BigOperators InnerProductSpace

variable {J S H : Type} [Fintype J] [Fintype S] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def form (x : H) (c : J → ℂ) (v : J → H) : ℝ :=
  ∑ i, (c i * ⟪x, v i⟫_ℂ).re

/-- Each tested word equality costs at most its own vector error times
the modulus of its coefficient; no factor counting auxiliary relators is
needed beyond the coefficient sum before terms are collected. -/
theorem form_perturbation (x : H) (hx : ‖x‖ ≤ 1) (c : J → ℂ) (u v : J → H)
    (ε : ℝ) (h : ∀ i, ‖u i - v i‖ ≤ ε) :
    |form x c u - form x c v| ≤ ε * ∑ i, ‖c i‖ := by
  have he (i : J) : (c i * ⟪x, u i⟫_ℂ).re - (c i * ⟪x, v i⟫_ℂ).re =
      (c i * ⟪x, u i - v i⟫_ℂ).re := by rw [inner_sub_right, mul_sub, Complex.sub_re]
  unfold form
  rw [← sum_sub_distrib]
  simp_rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ‖c i * ⟪x, u i - v i⟫_ℂ‖ := abs_re_le_norm _
    _ ≤ ‖c i‖ * (‖x‖ * ‖u i - v i‖) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
    _ ≤ ε * ‖c i‖ := by
      rw [mul_comm ε]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (by simpa using h i)

/-- Once a finite Gram identity has been exhibited, its quadratic positivity
transfers to the approximately identified word evaluation on a unit ball. -/
theorem evaluate_sos (x : H) (hx : ‖x‖ ≤ 1) (c : J → ℂ) (u v : J → H)
    (sq : S → H) (ε β C energy defect : ℝ)
    (hε : 0 ≤ ε) (hnear : ∀ i, ‖u i - v i‖ ≤ 2 * ε)
    (hbudget : (2 * ε) * ∑ i, ‖c i‖ ≤ β / 2)
    (hsos : form x c u = ∑ j, ‖sq j‖ ^ 2)
    (hform : form x c v = C * energy - defect + β / 2 * ‖x‖ ^ 2) :
    defect ≤ C * energy + β := by
  have hb : 0 ≤ β := by
    have hn : 0 ≤ (2 * ε) * ∑ i, ‖c i‖ := by positivity
    linarith only [hn, hbudget]
  have hp : 0 ≤ form x c u := by rw [hsos]; positivity
  have hd := (form_perturbation x hx c u v _ hnear).trans hbudget
  have hf := (le_abs_self _).trans hd
  have hn : ‖x‖ ^ 2 ≤ 1 := by
    nlinarith only [hx, norm_nonneg x, mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ 1 + ‖x‖ by positivity)]
  have hβ := mul_le_mul_of_nonneg_left hn (show 0 ≤ β / 2 by positivity)
  rw [hform] at hf
  linarith only [hp, hf, hβ]

/-- A rational upper bound on the total uncollected coefficient mass is
enough to compute an explicit strictly positive tolerance. -/
def rationalTolerance (β : ℚ) (massBound : ℕ) : ℚ :=
  β / (4 * (massBound + 1))

omit [Fintype J] [Fintype S] [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
theorem rationalTolerance_pos {β : ℚ} (hβ : 0 < β) (massBound : ℕ) :
    0 < rationalTolerance β massBound := by unfold rationalTolerance; positivity

theorem rationalTolerance_budget {β : ℚ} (hβ : 0 < β)
    (massBound : ℕ) (c : J → ℂ) (hc : (∑ i, ‖c i‖) ≤ massBound) :
    (2 * (rationalTolerance β massBound : ℝ)) * ∑ i, ‖c i‖ ≤ (β : ℝ) / 2 := by
  have hβr : 0 < (β : ℝ) := by exact_mod_cast hβ
  simp only [rationalTolerance, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one]
  have hden : 0 < (4 : ℝ) * (massBound + 1) := by positivity
  rw [mul_assoc, mul_comm ((β : ℝ) / _), ← mul_assoc,
    ← mul_div_assoc, div_le_iff₀ hden]
  nlinarith only [mul_le_mul_of_nonneg_left hc hβr.le, hβr]
end Papers.LowTotalDegree.BCSHalting.EffectiveCommutatorSOS
