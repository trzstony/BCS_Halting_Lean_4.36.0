module

public import Papers.LowTotalDegree.BCSHalting.ALTSpectralCoarea
import Mathlib.Tactic

/-! Trace-mass control of the pairs that can be cut by a threshold
above a positive lower endpoint. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActiveWeight

open Finset ALTSpectralCoarea

variable {I : Type} [Fintype I]

def indicator (v : I → ℝ) (a : ℝ) (i : I) : ℝ := if a ≤ v i then 1 else 0

omit [Fintype I] in
theorem indicator_nonneg (v : I → ℝ) (a : ℝ) (i : I) : 0 ≤ indicator v a i := by
  unfold indicator
  split <;> norm_num

theorem mass_bound (w : I × I → ℝ) (hw : ∀ x, 0 ≤ w x) (v : I → ℝ)
    (hv : ∀ i, 0 ≤ v i) (a : ℝ) (ha : 0 < a) (W : ℝ) (hW : 0 ≤ W)
    (hr : ∀ i, (∑ j, w (i, j)) ≤ W) (hc : ∀ j, (∑ i, w (i, j)) ≤ W) :
    activeMass w v a ≤ 2 * W * ((∑ i, v i) / a) := by
  let χ := indicator v a
  have hnv (i : I) : 0 ≤ χ i := indicator_nonneg _ _ _
  have hsum : (∑ i, χ i) ≤ (∑ i, v i) / a := by
    apply (le_div_iff₀ ha).2
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold χ indicator
    split
    · simpa
    · simpa using hv i
  have hmass : activeMass w v a ≤ ∑ x : I × I, w x * (χ x.1 + χ x.2) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases h₁ : a ≤ v x.1 <;> by_cases h₂ : a ≤ v x.2
    · simp only [supportWeight, h₁, h₂, or_self, ite_true, χ, indicator]
      linarith [hw x]
    · simp [supportWeight, h₁, h₂, χ, indicator]
    · simp [supportWeight, h₁, h₂, χ, indicator]
    · simp [supportWeight, h₁, h₂, χ, indicator]
  refine hmass.trans ?_
  simp only [Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i, ∑ j, w (i,j) * χ i) ≤ W * ∑ i, χ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (hnv i)
  have h2 : (∑ i, ∑ j, w (i,j) * χ j) ≤ W * ∑ i, χ i := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (hnv j)
  have h3 := mul_le_mul_of_nonneg_left hsum hW
  linarith

end Papers.LowTotalDegree.BCSHalting.ALTActiveWeight
