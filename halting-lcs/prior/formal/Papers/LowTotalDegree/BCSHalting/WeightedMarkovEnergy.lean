module
public import Papers.LowTotalDegree.BCSHalting.WeightedCoareaEnergy
import Mathlib.Tactic

/-! Exact Dirichlet-form identity for a reversible weighted finite walk. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedMarkovEnergy
open scoped BigOperators
open WeightedCoareaEnergy
variable {X : Type} [Fintype X]

theorem energy_eq (w : X → X → ℝ) (μ z : X → ℝ)
    (hs : ∀ x y, w x y = w y x) (hrow : ∀ x, ∑ y, w x y = μ x) :
    energy w z = (∑ x, μ x * (z x) ^ 2) - ∑ x, ∑ y, w x y * z x * z y := by
  have hL : (∑ x, ∑ y, w x y * (z x) ^ 2) = ∑ x, μ x * (z x) ^ 2 := by
    simp_rw [← Finset.sum_mul, hrow]
  have hR : (∑ x, ∑ y, w x y * (z y) ^ 2) = ∑ x, ∑ y, w x y * (z x) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [hs y x]
  have he (x y : X) : w x y * (z x - z y) ^ 2 =
      w x y * (z x) ^ 2 + w x y * (z y) ^ 2 - 2 * (w x y * z x * z y) := by ring
  unfold energy
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hR, hL]
  ring

end Papers.LowTotalDegree.BCSHalting.WeightedMarkovEnergy
