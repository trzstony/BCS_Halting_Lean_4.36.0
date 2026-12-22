module

public import Papers.LowTotalDegree.TupleIndividualLineBridge
import Mathlib.Tactic

/-! The actual simultaneous individual-degree verifier: two independent uniform
question types, a uniform axis and extra label, a uniform point and a raw
uniform direction. Unused random registers integrate to one. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling Matrix Cslib.Quantum EndToEnd StrategyMatrix BCSHalting
open BCSHalting.RecoveryDistance (prob_nonneg)
open scoped ComplexOrder

variable {F I L ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype L] [Nonempty L]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m d : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "Sym" => (I → F)
local notation "Word" => (Pt → Sym)
local notation "D" => ((m + 1) * d)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Each party's answer families for the three actual question types. -/
structure IndividualVerifierPlayer (F I L H : Type) [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (m d : ℕ) where
  point : (Fin (m + 1) → F) → POVM (I → F) H
  axis : L → Fin (m + 1) → (Fin m → F) → POVM (I → Fin (d + 1) → F) H
  diagonal : L → Fin (m + 1) → (Fin (m + 1) → F) → (Fin (m + 1) → F) →
    POVM (I → Fin ((m + 1) * d + 1) → F) H

/-- Conditional loss given the uniform axis and two type tags. 0=point,
1=axis, 2=diagonal. Axis/diagonal pairs do not impose a test, and the raw
direction is always exposed to a diagonal question. -/
noncomputable def individualBranchReject (ρ : Density)
    (M : IndividualVerifierPlayer F I L ι m d) (N : IndividualVerifierPlayer F I L κ m d)
    (t : Fin (m + 1) × Fin 3 × Fin 3) : ℝ :=
  let (j, a, b) := t
  if a = 0 then
    if b = 0 then
      avg univ (fun x => MixedBlock.prob ρ (M.point x) (N.point x) (· ≠ ·))
    else if b = 1 then avg univ (fun l => avg univ (fun x =>
      MixedBlock.prob ρ (M.point x) (axisEvalPOVM (N.axis l) j x) (· ≠ ·)))
    else avg univ (fun l => avg univ (fun x => avg univ (fun raw =>
      MixedBlock.prob ρ (M.point x) (N.diagonal l j raw (individualDiagRepresentative j x raw))
        (fun w a => w ≠ individualDiagonalWord (suffixDirection j raw) a x))))
  else if a = 1 then
    if b = 0 then avg univ (fun l => avg univ (fun x =>
      MixedBlock.prob ρ (axisEvalPOVM (M.axis l) j x) (N.point x) (· ≠ ·)))
    else if b = 1 then avg univ (fun l => avg univ (fun x : Pt =>
      let y := x ∘ axisSplitEquiv j ∘ Sum.inr
      MixedBlock.prob ρ (M.axis l j y) (N.axis l j y) (· ≠ ·)))
    else 0
  else
    if b = 0 then individualDiagonalReject ρ M.diagonal N.point j
    else if b = 1 then 0
    else avg univ (fun l => avg univ (fun x => avg univ (fun raw =>
      let y := individualDiagRepresentative j x raw
      MixedBlock.prob ρ (M.diagonal l j raw y) (N.diagonal l j raw y) (· ≠ ·))))

noncomputable def individualVerifierReject (ρ : Density)
    (M : IndividualVerifierPlayer F I L ι m d) (N : IndividualVerifierPlayer F I L κ m d) : ℝ :=
  (∑ t, individualBranchReject ρ M N t) / (9 * (m + 1 : ℕ))

omit [Nonempty I] [Nonempty L] in
theorem individualBranchReject_nonneg {ρ : Density} (hρ : ρ.PosSemidef)
    (M : IndividualVerifierPlayer F I L ι m d) (N : IndividualVerifierPlayer F I L κ m d)
    (t : Fin (m + 1) × Fin 3 × Fin 3) : 0 ≤ individualBranchReject ρ M N t := by
  obtain ⟨j, a, b⟩ := t
  unfold individualBranchReject
  dsimp only
  split_ifs <;> try exact le_rfl
  all_goals try unfold individualDiagonalReject
  all_goals repeat (apply avg_nonneg; intro _ _)
  all_goals exact prob_nonneg hρ _ _ _

set_option maxHeartbeats 1000000 in
-- Elaborating the nine branch experiment and the selected strategy's typed wire alphabets.
theorem simultaneous_individual_degree
    (hq : 2 * D + 1 ≤ Fintype.card F) {R : ℝ} (hR : 1 ≤ R)
    (hcl : EndToEnd.Classical (EndToEnd.code F (m + 1) D) lineLaw R)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : IndividualVerifierPlayer F I L ι m d) (N : IndividualVerifierPlayer F I L κ m d)
    (hM : ∀ l j y, IsProjPOVM (M.axis l j y)) (hN : ∀ x, IsProjPOVM (N.point x)) :
    let δ := individualVerifierReject ρ M N
    let K := sharpBlockConstant (6 * R)
    let bound := (756 * K + 252) * (m + 1 : ℕ) * δ
    ∃ GA : POVM Word ι, ∃ GB : POVM Word κ, IsProjPOVM GA ∧ IsProjPOVM GB ∧
      (∀ w, ¬IndividualTuple (d := d) (show D < Fintype.card F by omega) w →
        GA.effect w = 0 ∧ GB.effect w = 0) ∧
      avg univ (fun x => MixedBlock.prob ρ GA (N.point x) (fun w b => w x ≠ b)) ≤ bound ∧
      avg univ (fun x => MixedBlock.prob ρ (M.point x) GB (fun a w => a ≠ w x)) ≤ bound ∧
      MixedBlock.prob ρ GA GB (· ≠ ·) ≤ bound := by
  apply simultaneous_individual_degree_of_observed_branches hq hR hcl hρ hρ1 M.point N.point
    M.axis hM hN (individualDiagonalPOVM M.diagonal) (individualDiagonalPOVM_legal M.diagonal)
    (individualBranchReject ρ M N) (individualBranchReject_nonneg hρ M N) le_rfl
  · intro j
    simp [individualBranchReject]
  · intro j
    simp [individualBranchReject]
  · have h := individualDiagonal_labeled_loss hρ M.diagonal N.point
    simpa only [individualBranchReject, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false, ite_true] using h

end Papers.LowTotalDegree.Tuple
