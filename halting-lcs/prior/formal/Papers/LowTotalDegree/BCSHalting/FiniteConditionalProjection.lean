module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Orthogonality for a finite conditional law in the weighted Hilbert inner
product. The weights may vanish or be nonuniform. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteConditionalProjection

open Finset
open scoped InnerProductSpace

variable {Ω K H : Type*} [Fintype Ω] [DecidableEq K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def fiber (key : Ω → K) (k : K) : Finset Ω :=
  univ.filter fun x => key x = k

noncomputable def mean (w : Ω → ℝ) (key : Ω → K) (f : Ω → H) (k : K) : H :=
  (∑ x ∈ fiber key k, w x)⁻¹ • ∑ x ∈ fiber key k, w x • f x

theorem mean_weighted_sum (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (key : Ω → K) (f : Ω → H) (k : K) :
    (∑ x ∈ fiber key k, w x) • mean w key f k = ∑ x ∈ fiber key k, w x • f x := by
  unfold mean
  by_cases h : (∑ x ∈ fiber key k, w x) = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hw x)).mp h
    rw [h, zero_smul]
    symm
    exact Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_smul]
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The residual is orthogonal to every function of the revealed data. -/
theorem residual_orthogonal (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (key : Ω → K) (f : Ω → H) (g : K → H) :
    ∑ x, w x * ⟪f x - mean w key f (key x), g (key x)⟫_ℝ = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := univ.image key) (g := key)
    (by simp : Set.MapsTo key (univ : Finset Ω) (univ.image key : Finset K))]
  apply Finset.sum_eq_zero
  intro k _
  change (∑ x ∈ fiber key k, _) = 0
  calc
    _ = ∑ x ∈ fiber key k, ⟪w x • (f x - mean w key f k), g k⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro x hx
      have hk : key x = k := (Finset.mem_filter.mp hx).2
      simp only [hk, real_inner_smul_left]
    _ = 0 := by
      simp only [← sum_inner, smul_sub, sum_sub_distrib, ← sum_smul, mean_weighted_sum w hw,
        sub_self, inner_zero_left]

/-- Pythagoras in the weighted finite law, with the residual on the
original vector space. No positivity of individual fiber masses is needed. -/
theorem pythagoras (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (key : Ω → K) (f : Ω → H) :
    (∑ x, w x * ‖f x‖ ^ 2) =
      (∑ x, w x * ‖f x - mean w key f (key x)‖ ^ 2) +
      ∑ x, w x * ‖mean w key f (key x)‖ ^ 2 := by
  have hnorm (x : Ω) : ‖f x‖ ^ 2 =
      ‖f x - mean w key f (key x)‖ ^ 2 +
      2 * ⟪f x - mean w key f (key x), mean w key f (key x)⟫_ℝ +
      ‖mean w key f (key x)‖ ^ 2 := by
    rw [← norm_add_sq_real, sub_add_cancel]
  conv_lhs =>
    simp only [hnorm, mul_add, sum_add_distrib]
  have hc : (∑ x, w x *
      (2 * ⟪f x - mean w key f (key x), mean w key f (key x)⟫_ℝ)) = 0 := by
    calc
      _ = 2 * ∑ x, w x * ⟪f x - mean w key f (key x), mean w key f (key x)⟫_ℝ := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [residual_orthogonal w hw key f (mean w key f), mul_zero]
  rw [hc, add_zero]

end Papers.LowTotalDegree.BCSHalting.FiniteConditionalProjection
