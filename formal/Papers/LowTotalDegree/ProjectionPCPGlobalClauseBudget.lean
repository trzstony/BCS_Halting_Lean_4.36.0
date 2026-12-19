module

public import Papers.LowTotalDegree.ProjectionPCPOuterClauseEvents
import Mathlib.Tactic

/-! Average the genuine outer-decoder clause failure, with the exact
factor two for conditioning on the clause type and the factor two for
the polynomial collision detector. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPGlobalClauseBudget

open Finset Cslib.Quantum EndToEnd
open BCSHalting LocalVerifierSampler
open ProjectionPCPCurves ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFirstLineDecode ProjectionPCPFirstCurveBound ProjectionPCPFieldRecovery
open ProjectionPCPOuterClauseChain ProjectionPCPOuterClauseEvents
open ProjectionPCPSecondLineDecode ProjectionPCPOuterClauseCollision
open ProjectionPCPClauseEvents ProjectionPCPClauseBudget
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)
local notation "Outer" => (Fin m → F)

variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)

def clausePairAverage (f : Fin ℓ → Outer → ℝ) : ℝ :=
  𝔼 i : Fin ℓ, 𝔼 w : Outer, f i w

omit [Field F] [DecidableEq F] in
theorem clausePairAverage_mono {f g : Fin ℓ → Outer → ℝ} (h : ∀ i w, f i w ≤ g i w) :
    clausePairAverage f ≤ clausePairAverage g := by
  simp only [clausePairAverage, Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun i _ => ?_
  exact div_le_div_of_nonneg_right (sum_le_sum fun w _ => h i w) (by positivity)

omit [Field F] [DecidableEq F] in
theorem clausePairAverage_add (f g : Fin ℓ → Outer → ℝ) :
    clausePairAverage (fun i w => f i w + g i w) = clausePairAverage f + clausePairAverage g := by
  simp only [clausePairAverage, Finset.expect_add_distrib]

omit [Field F] [DecidableEq F] in
theorem clausePairAverage_scale (a : ℝ) (f : Fin ℓ → Outer → ℝ) :
    clausePairAverage (fun i w => a * f i w) = a * clausePairAverage f := by
  simp only [clausePairAverage, ← Finset.mul_expect]

theorem clauseCondition_exact (f : Job F m ℓ → ℝ) (h : ∀ l : Line F m, f (.inl l) = 0) :
    clausePairAverage (fun i w => f (.inr (i, w))) = 2 * jobAverage f := by
  simp_rw [clausePairAverage, jobAverage, h, Finset.expect_const_zero]
  ring

theorem average_final_collision (P : Job F m ℓ → POVM (Pt → F) ι) (B : POVM (Outer → F) κ)
    (hP : ∀ j f, f ∉ code F s s → (P j).effect f = 0)
    (hB : ∀ g, g ∉ code F m (outerDegree s) → B.effect g = 0)
    (hRoom : 6 * outerDegree s ≤ Fintype.card F - 3) (hRoom' : 3 < Fintype.card F) :
    clausePairAverage (finalPolyMismatch C S P B) ≤
      2 * clauseAverage C (wholeOuterCompare C S P B) := by
  have hh := clausePairAverage_mono (outer_poly_collision C S P B hP hB hRoom hRoom')
  rw [clausePairAverage_scale] at hh
  exact hh

theorem globalClauseBudget (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (P : Job F m ℓ → POVM (Pt → F) ι) (Q : Job F m ℓ → POVM (Pt → F) κ)
    (B : POVM (Outer → F) κ)
    (hP : ∀ j f, f ∉ code F s s → (P j).effect f = 0)
    (hB : ∀ g, g ∉ code F m (outerDegree s) → B.effect g = 0)
    (hRoom : 6 * outerDegree s ≤ Fintype.card F - 3) (hRoom' : 3 < Fintype.card F) :
    (𝔼 i : Fin ℓ, globalClauseFailure C S read signs B i) ≤
      2 * innerWordClauseFailure C S read signs P Q +
        2 * clauseAverage C (wholeOuterCompare C S P B) := by
  have h := clausePairAverage_mono (global_clause_failure_le C S read signs P Q B hP hB)
  rw [clausePairAverage_add] at h
  let f (j : Job F m ℓ) :=
    MixedBlock.prob S.state (P j) (Q j) (fun g _ => wordClauseOK C read signs j g = false)
  have hZero (l : Line F m) : f (.inl l) = 0 := by simp [f, wordClauseOK, MixedBlock.prob]
  change _ ≤ clausePairAverage (fun i w => f (.inr (i, w))) +
    clausePairAverage (finalPolyMismatch C S P B) at h
  rw [clauseCondition_exact f hZero] at h
  have h' := h.trans (add_le_add le_rfl (average_final_collision C S P B hP hB hRoom hRoom'))
  simpa only [clausePairAverage, Fintype.expect_const, f, innerWordClauseFailure] using h'

end Papers.LowTotalDegree.ProjectionPCPGlobalClauseBudget
