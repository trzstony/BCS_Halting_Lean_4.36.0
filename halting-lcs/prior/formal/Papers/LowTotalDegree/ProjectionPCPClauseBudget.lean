module

public import Papers.LowTotalDegree.ProjectionPCPClauseEvents
public import Papers.LowTotalDegree.ProjectionPCPFieldRecovery
import Mathlib.Tactic

/-! The first clause-violation rate on the actual job decoder:
the designated clause bits fail with probability at most 39Ke.
This estimate is for the same inner decoders that enter the
second line application. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPClauseBudget

open BCSHalting
open Finset Cslib.Quantum EndToEnd
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFieldScore
open ProjectionPCPFirstLineDecode ProjectionPCPFirstLineAveraged
open ProjectionPCPFirstCurveChain ProjectionPCPFirstCurveAverage ProjectionPCPFirstCurveCollision
open ProjectionPCPFirstCurveBound ProjectionPCPFieldRecovery ProjectionPCPClauseEvents
open ProjectionPCPErrorBudget
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)

variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)

def innerWordClauseFailure (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (P : Job F m ℓ → POVM (Pt → F) ι) (Q : Job F m ℓ → POVM (Pt → F) κ) : ℝ :=
  jobAverage fun j =>
    MixedBlock.prob S.state (P j) (Q j) (fun f _ => wordClauseOK C read signs j f = false)

theorem innerAverage_of_curve (hq : 4 < Fintype.card F) (f : Job F m ℓ → F → Pt → ℝ) :
    innerAverage C (fun j t w _ => f j t w) = curveAverage C f := by
  unfold innerAverage
  simp_rw [Finset.expect_const (inner_nonempty C hq _)]

theorem clause_failure_average_le (hq : 4 < Fintype.card F)
    (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (P : Job F m ℓ → POVM (Pt → F) ι) (Q : Job F m ℓ → POVM (Pt → F) κ)
    (hQ : ∀ j g, g ∉ code F s s → (Q j).effect g = 0) :
    innerWordClauseFailure C S read signs P Q ≤
      rawSecondLoss C S read signs + curvePolynomialError C S Q + jobAverage (pairError S P Q) := by
  have hh := innerAverage_mono C (fun j t w u => clause_failure_le C S P Q hQ read signs j t w u)
  rw [innerAverage_add, innerAverage_add, innerAverage_job C hq, innerAverage_job C hq,
    innerAverage_of_curve C hq] at hh
  exact hh

theorem clause_failure_39 (hq : 4 < Fintype.card F)
    (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (P : Job F m ℓ → POVM (Pt → F) ι) (Q : Job F m ℓ → POVM (Pt → F) κ)
    (hQ : ∀ j g, g ∉ code F s s → (Q j).effect g = 0)
    (hPair : jobAverage (pairError S P Q) ≤ sharpBlockConstant 100 * actualFirstLoss C S)
    (hPoly : curvePolynomialError C S Q ≤
      6 * (rawSecondLoss C S read signs + 2 * sharpBlockConstant 100 * actualFirstLoss C S)) :
    innerWordClauseFailure C S read signs P Q ≤
      39 * sharpBlockConstant 100 * fieldLoss C S read signs := by
  have hK : 1 ≤ sharpBlockConstant 100 := by norm_num [sharpBlockConstant]
  obtain ⟨h₁, h₂, h₃⟩ := loss_nonneg C S read signs
  have hSum := losses_sum C S read signs
  have hE : 0 ≤ fieldLoss C S read signs := by linarith only [hSum, h₁, h₂, h₃]
  obtain ⟨hPoly', _, hBudget⟩ := inner_field_budget hK hE h₁ h₂ h₃ hSum
  have hTransfer := clause_failure_average_le C S hq read signs P Q hQ
  linarith only [hTransfer, hPair, hPoly.trans hPoly', hBudget]

end Papers.LowTotalDegree.ProjectionPCPClauseBudget
