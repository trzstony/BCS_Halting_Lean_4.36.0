module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-! Optimizing the variational payoff in (M7). The maximizing auxiliary vector is mixed along
with the maximizing pair; the analogous claim for a supremum of separate concave functions
without this joint condition would be false. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Set

/-- Curvature in the challenger variable: take the upper envelope of affine payoffs. -/
theorem supremum_convex_challenger {Q Z : Type*} [AddCommGroup Q] [Module ℝ Q] [Nonempty Z]
    {D : Set Q} (hD : Convex ℝ D) (L : Q → Z → ℝ)
    (hbdd : ∀ q ∈ D, BddAbove (range (L q)))
    (hcv : ∀ z, ConvexOn ℝ D (fun q => L q z)) :
    ConvexOn ℝ D (fun q => sSup (range (L q))) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨z, rfl⟩
  exact ((hcv z).2 hx hy ha hb hab).trans
    (add_le_add
      (mul_le_mul_of_nonneg_left (le_csSup (hbdd x hx) (mem_range_self z)) ha)
      (mul_le_mul_of_nonneg_left (le_csSup (hbdd y hy) (mem_range_self z)) hb))

/-- Curvature in the maximizing pair under joint concavity and attainment on the regularized
domain. This requires attainment only for the two auxiliary maximizers being mixed. -/
theorem supremum_concave_pair {P Z : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Z] [Module ℝ Z] {D : Set P} (hD : Convex ℝ D)
    (L : P → Z → ℝ) (hbdd : ∀ p ∈ D, BddAbove (range (L p)))
    (hmax : ∀ p ∈ D, ∃ z, L p z = sSup (range (L p)))
    (hcc : ConcaveOn ℝ (D ×ˢ (univ : Set Z)) (fun pz => L pz.1 pz.2)) :
    ConcaveOn ℝ D (fun p => sSup (range (L p))) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨v, hv⟩ := hmax x hx
  obtain ⟨w, hw⟩ := hmax y hy
  change a • sSup (range (L x)) + b • sSup (range (L y)) ≤ sSup (range (L (a • x + b • y)))
  rw [← hv, ← hw]
  have hx' : (x, v) ∈ D ×ˢ (univ : Set Z) := ⟨hx, mem_univ _⟩
  have hy' : (y, w) ∈ D ×ˢ (univ : Set Z) := ⟨hy, mem_univ _⟩
  have h := hcc.2 hx' hy' ha hb hab
  change a • L x v + b • L y w ≤ L (a • x + b • y) (a • v + b • w) at h
  exact h.trans (le_csSup (hbdd _ (hD hx hy ha hb hab)) (mem_range_self _))

end Papers.LowTotalDegree.RevisedTensor
