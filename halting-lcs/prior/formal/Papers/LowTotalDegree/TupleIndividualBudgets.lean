module

public import Papers.LowTotalDegree.TupleDiagonalSlice
public import Papers.LowTotalDegree.TupleAxisModel
import Mathlib.Tactic

/-! Extract the actual axis and point budgets from the uniform two-type
registers and the uniform axis index. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling

variable {m : ℕ}

private theorem selected_uniform_branch_sum (r : Fin (m + 1) × Fin 3 × Fin 3 → ℝ)
    (hr : ∀ t, 0 ≤ r t) (a b : Fin 3) :
    (∑ j, r (j, a, b)) ≤ ∑ t, r t := by
  classical
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun j _ => ?_
  have h₁ : r (j, a, b) ≤ ∑ k, r (j, a, k) :=
    single_le_sum (fun k _ => hr (j, a, k)) (mem_univ b)
  have h₂ : (∑ k, r (j, a, k)) ≤ ∑ i, ∑ k, r (j, i, k) := by
    exact single_le_sum (fun i _ => sum_nonneg (fun k _ => hr (j, i, k))) (mem_univ a)
  exact h₁.trans (by simpa only [Fintype.sum_prod_type] using h₂)

/-- The two exactly normalized budgets needed by axis correction. The
point–point experiment ignores the axis label, so its charge is independent
of the dimension factor. -/
theorem individual_axis_point_budgets (r : Fin (m + 1) × Fin 3 × Fin 3 → ℝ)
    (hr : ∀ t, 0 ≤ r t) (δ e : ℝ) (hδ : (∑ t, r t) / (9 * (m + 1 : ℕ)) ≤ δ)
    (he : ∀ j, r (j, 0, 0) = e) :
    (∑ j, r (j, 1, 0)) ≤ 9 * (m + 1 : ℕ) * δ ∧ e ≤ 9 * δ := by
  have hp : 0 < (9 : ℝ) * (m + 1 : ℕ) := by positivity
  have hAll : (∑ t, r t) ≤ 9 * (m + 1 : ℕ) * δ := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp hδ
  refine ⟨(selected_uniform_branch_sum r hr 1 0).trans hAll, ?_⟩
  have hh := (selected_uniform_branch_sum r hr 0 0).trans hAll
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  have hfin : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  apply (le_of_mul_le_mul_left _ hfin)
  linarith only [hh]

end Papers.LowTotalDegree.Tuple
