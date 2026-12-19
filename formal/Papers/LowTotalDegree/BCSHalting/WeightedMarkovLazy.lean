module
public import Papers.LowTotalDegree.BCSHalting.WeightedMarkovEnergy
import Mathlib.Tactic

/-! Exact reversible geometry and lazy positive contraction in finite
weighted coordinates, without a uniform-weight hypothesis. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedMarkovLazy
open scoped BigOperators
open WeightedMarkovEnergy WeightedCoareaEnergy
variable {X : Type} [Fintype X] [DecidableEq X]

noncomputable def lazyWeight (w : X → X → ℝ) (μ : X → ℝ) (x y : X) : ℝ :=
  (w x y + if x = y then μ x else 0) / 2

omit [Fintype X] in
theorem lazy_symm (w : X → X → ℝ) (μ : X → ℝ)
    (hs : ∀ x y, w x y = w y x) (x y : X) :
    lazyWeight w μ x y = lazyWeight w μ y x := by
  by_cases he : x = y
  · subst y
    rfl
  · have hne : y ≠ x := Ne.symm he
    simp [lazyWeight, he, hne, hs x y]

theorem lazy_rows (w : X → X → ℝ) (μ : X → ℝ)
    (hrow : ∀ x, ∑ y, w x y = μ x) (x : X) :
    ∑ y, lazyWeight w μ x y = μ x := by
  unfold lazyWeight
  rw [← Finset.sum_div, Finset.sum_add_distrib, hrow, Finset.sum_ite_eq]
  simp

omit [Fintype X] in
theorem lazy_nonneg (w : X → X → ℝ) (μ : X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hμ : ∀ x, 0 ≤ μ x) (x y : X) :
    0 ≤ lazyWeight w μ x y := by
  unfold lazyWeight
  exact div_nonneg (add_nonneg (hn x y) (by split <;> simp [hμ])) (by norm_num)

omit [DecidableEq X] in
theorem reversible_inner (w : X → X → ℝ) (hs : ∀ x y, w x y = w y x) (z f : X → ℝ) :
    (∑ x, ∑ y, w x y * z x * f y) = ∑ x, ∑ y, w x y * f x * z y := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [hs y x]
  ring

omit [DecidableEq X] in
theorem form_lower (w : X → X → ℝ) (μ z : X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (hrow : ∀ x, ∑ y, w x y = μ x) :
    -(∑ x, μ x * (z x) ^ 2) ≤ ∑ x, ∑ y, w x y * z x * z y := by
  have hf := energy_nonneg w (fun _ => 0) hn
  have hL : (∑ x, ∑ y, w x y * (z x) ^ 2) = ∑ x, μ x * (z x) ^ 2 := by
    simp_rw [← Finset.sum_mul, hrow]
  have hR : (∑ x, ∑ y, w x y * (z y) ^ 2) = ∑ x, ∑ y, w x y * (z x) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [hs y x]
  have hpoint (x y : X) : -(w x y * (z x) ^ 2 + w x y * (z y) ^ 2) ≤
      2 * (w x y * z x * z y) := by
    nlinarith only [mul_nonneg (hn x y) (sq_nonneg (z x + z y))]
  have h := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpoint x y)
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [hR, hL] at h
  linarith

theorem lazy_form_eq (w : X → X → ℝ) (μ z : X → ℝ) :
    (∑ x, ∑ y, lazyWeight w μ x y * z x * z y) =
      ((∑ x, ∑ y, w x y * z x * z y) + ∑ x, μ x * (z x) ^ 2) / 2 := by
  have h (x y : X) : lazyWeight w μ x y * z x * z y =
      (w x y * z x * z y + (if x = y then μ x * (z x) ^ 2 else 0)) / 2 := by
    by_cases he : x = y
    · subst y
      simp only [lazyWeight, ite_true]
      ring
    · simp only [lazyWeight, he, ite_false, add_zero]
      ring
  simp_rw [h, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem lazy_form_bounds (w : X → X → ℝ) (μ z : X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∀ x y, w x y = w y x) (hrow : ∀ x, ∑ y, w x y = μ x) :
    0 ≤ (∑ x, ∑ y, lazyWeight w μ x y * z x * z y) ∧
      (∑ x, ∑ y, lazyWeight w μ x y * z x * z y) ≤ ∑ x, μ x * (z x) ^ 2 := by
  constructor
  · rw [lazy_form_eq]
    have h := form_lower w μ z hn hs hrow
    linarith
  · have h := energy_nonneg (lazyWeight w μ) z (lazy_nonneg w μ hn hμ)
    rw [energy_eq _ μ z (lazy_symm w μ hs) (lazy_rows w μ hrow)] at h
    linarith

end Papers.LowTotalDegree.BCSHalting.WeightedMarkovLazy
