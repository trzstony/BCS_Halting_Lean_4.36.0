module

public import Papers.LowTotalDegree.ProjectionPCPClause
public import CslibFrontier.Logics.Propositional.CNF.UnsatVal
import Mathlib.Tactic

/-! The uniform clause-index law counts multiplicities exactly and
identifies its rejection probability with the pinned PCP source value. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPClauseLaw

open Cslib.Logic.PL ProjectionPCPClause Finset
open scoped BigOperators

variable {V : Type}

open Classical in
theorem table_reject_count (φ : CNF V) (h : ∀ c ∈ φ, c.length = 3)
    (σ : V → Bool) :
    φ.countUnsat σ =
      (univ.filter fun j : Fin φ.length => ∀ i, σ (table φ h j i).1 ≠ (table φ h j i).2).card := by
  rw [CNF.countUnsat_eq_card]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  rw [← not_exists, ← table_clause_eval φ h σ j]
  cases hEval : φ[j].eval σ <;> simp

open Classical in
theorem table_reject_expect (φ : CNF V) (h : ∀ c ∈ φ, c.length = 3)
    (σ : V → Bool) :
    (𝔼 j : Fin φ.length,
      if ∀ i, σ (table φ h j i).1 ≠ (table φ h j i).2 then (1 : ℝ) else 0) =
        (φ.countUnsat σ : ℝ) / φ.length := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fin, table_reject_count φ h σ]

open Classical in
theorem unsatVal_le_table_reject (φ : CNF V) (h : ∀ c ∈ φ, c.length = 3)
    (σ : V → Bool) :
    φ.unsatVal ≤ 𝔼 j : Fin φ.length,
      if ∀ i, σ (table φ h j i).1 ≠ (table φ h j i).2 then (1 : ℝ) else 0 := by
  rw [table_reject_expect φ h σ]
  exact φ.unsatVal_le σ

end Papers.LowTotalDegree.ProjectionPCPClauseLaw
