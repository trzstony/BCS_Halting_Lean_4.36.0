module

public import Papers.LowTotalDegree.TupleIndividualVerifier
import Mathlib.Tactic

/-! The exact individual-degree sampler on raw replies after parsing. A
malformed reply is a distinct outcome, even if both parsers fail. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling Matrix MvPolynomial Cslib.Quantum EndToEnd StrategyMatrix
open BCSHalting.RecoveryDistance (prob_mono prob_map prob_nonneg)
open scoped ComplexOrder

section Parsed

variable {A B C ι κ : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A comparison accepts precisely when both replies parse and the readouts match. -/
def parsedMismatch (f : A → C) (g : B → C) (a : Option A) (b : Option B) : Prop :=
  a = none ∨ b = none ∨ a.map f ≠ b.map g

omit [Fintype C] [DecidableEq C] in
theorem legalize_readout_le [DecidableEq A] [DecidableEq B]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    (M : POVM (Option A) ι) (N : POVM (Option B) κ)
    (a₀ : A) (b₀ : B) (f : A → C) (g : B → C) :
    MixedBlock.prob ρ (mapOutcome (fun a => a.getD a₀) M)
      (mapOutcome (fun b => b.getD b₀) N) (fun a b => f a ≠ g b) ≤
      MixedBlock.prob ρ M N (parsedMismatch f g) := by
  rw [prob_map hρ]
  apply prob_mono hρ
  intro a b h
  cases a <;> cases b <;> simp [parsedMismatch]
  simpa [parsedMismatch] using h

theorem legalize_comparison_le
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    (M : POVM (Option A) ι) (N : POVM (Option B) κ)
    (a₀ : A) (b₀ : B) (f : A → C) (g : B → C) :
    MixedBlock.prob ρ (mapOutcome (f ∘ fun a => a.getD a₀) M)
      (mapOutcome (g ∘ fun b => b.getD b₀) N) (· ≠ ·) ≤
      MixedBlock.prob ρ M N (parsedMismatch f g) := by
  classical
  rw [prob_map hρ]
  have h := legalize_readout_le hρ M N a₀ b₀ f g
  rwa [prob_map hρ] at h

private theorem mapOutcome_comp [DecidableEq B] (f : A → B) (g : B → C) (M : POVM A ι) :
    mapOutcome g (mapOutcome f M) = mapOutcome (g ∘ f) M := by
  apply POVM.ext
  intro c
  simp only [mapOutcome_effect]
  rw [sum_fiberwise_eq_sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext a
  simp

end Parsed

section RawSampler

variable {F I L ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype L] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {m d : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "Sym" => (I → F)
local notation "Axis" => (I → Fin (d + 1) → F)
local notation "Diag" => (I → Fin ((m + 1) * d + 1) → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Projective reply families may return a malformed string for any question.
All unparseable strings of a given type are grouped in `none`. -/
structure RawIndividualPlayer (F I L H : Type) [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (m d : ℕ) where
  point : (Fin (m + 1) → F) → POVM (Option (I → F)) H
  axis : L → Fin (m + 1) → (Fin m → F) → POVM (Option (I → Fin (d + 1) → F)) H
  diagonal : L → Fin (m + 1) → (Fin (m + 1) → F) → (Fin (m + 1) → F) →
    POVM (Option (I → Fin ((m + 1) * d + 1) → F)) H

variable {H : Type} [Fintype H] [DecidableEq H]

/-- One common local readout, mapping parse failures to the zero reply. -/
noncomputable def RawIndividualPlayer.legalize (M : RawIndividualPlayer F I L H m d) :
    IndividualVerifierPlayer F I L H m d where
  point x := mapOutcome (fun a => a.getD 0) (M.point x)
  axis l j y := mapOutcome (fun a => a.getD 0) (M.axis l j y)
  diagonal l j v y := mapOutcome (fun a => a.getD 0) (M.diagonal l j v y)

noncomputable def rawAxisValue (j : Fin (m + 1)) (x : Pt) (a : Axis) : Sym :=
  fun i => eval (x ∘ axisSplitEquiv j ∘ Sum.inl) (axisPolynomial (a i))

/-- The raw comparison executes the original test with the same sampled
point, raw direction and independent question tags. No comparison is made
in the two axis/diagonal branches. -/
noncomputable def rawIndividualBranchReject (ρ : Density)
    (M : RawIndividualPlayer F I L ι m d) (N : RawIndividualPlayer F I L κ m d)
    (t : Fin (m + 1) × Fin 3 × Fin 3) : ℝ :=
  let (j, a, b) := t
  if a = 0 then
    if b = 0 then
      avg univ (fun x => MixedBlock.prob ρ (M.point x) (N.point x) (parsedMismatch id id))
    else if b = 1 then avg univ (fun l => avg univ (fun x : Pt =>
      let y := x ∘ axisSplitEquiv j ∘ Sum.inr
      MixedBlock.prob ρ (M.point x) (N.axis l j y) (parsedMismatch id (rawAxisValue j x))))
    else avg univ (fun l => avg univ (fun x => avg univ (fun raw =>
      MixedBlock.prob ρ (M.point x) (N.diagonal l j raw (individualDiagRepresentative j x raw))
        (parsedMismatch id (fun c => individualDiagonalWord (suffixDirection j raw) c x)))))
  else if a = 1 then
    if b = 0 then avg univ (fun l => avg univ (fun x : Pt =>
      let y := x ∘ axisSplitEquiv j ∘ Sum.inr
      MixedBlock.prob ρ (M.axis l j y) (N.point x) (parsedMismatch (rawAxisValue j x) id)))
    else if b = 1 then avg univ (fun l => avg univ (fun x : Pt =>
      let y := x ∘ axisSplitEquiv j ∘ Sum.inr
      MixedBlock.prob ρ (M.axis l j y) (N.axis l j y) (parsedMismatch id id)))
    else 0
  else
    if b = 0 then avg univ (fun l => avg univ (fun x => avg univ (fun raw =>
      MixedBlock.prob ρ (M.diagonal l j raw (individualDiagRepresentative j x raw)) (N.point x)
        (parsedMismatch (fun c => individualDiagonalWord (suffixDirection j raw) c x) id))))
    else if b = 1 then 0
    else avg univ (fun l => avg univ (fun x => avg univ (fun raw =>
      let y := individualDiagRepresentative j x raw
      MixedBlock.prob ρ (M.diagonal l j raw y) (N.diagonal l j raw y) (parsedMismatch id id))))

noncomputable def rawIndividualVerifierReject (ρ : Density)
    (M : RawIndividualPlayer F I L ι m d) (N : RawIndividualPlayer F I L κ m d) : ℝ :=
  (∑ t, rawIndividualBranchReject ρ M N t) / (9 * (m + 1 : ℕ))

theorem rawIndividualBranchReject_nonneg {ρ : Density} (hρ : ρ.PosSemidef)
    (M : RawIndividualPlayer F I L ι m d) (N : RawIndividualPlayer F I L κ m d)
    (t : Fin (m + 1) × Fin 3 × Fin 3) : 0 ≤ rawIndividualBranchReject ρ M N t := by
  obtain ⟨j, a, b⟩ := t
  unfold rawIndividualBranchReject
  dsimp only
  split_ifs <;> try exact le_rfl
  all_goals repeat (apply avg_nonneg; intro _ _)
  all_goals exact prob_nonneg hρ _ _ _

set_option maxHeartbeats 1800000 in
-- The nine branches contain different finite dependent function answer alphabets.
/-- Local legalization cannot increase the loss in any branch of the actual test. -/
theorem individualBranchReject_legalize_le {ρ : Density} (hρ : ρ.PosSemidef)
    (M : RawIndividualPlayer F I L ι m d) (N : RawIndividualPlayer F I L κ m d)
    (t : Fin (m + 1) × Fin 3 × Fin 3) :
    individualBranchReject ρ M.legalize N.legalize t ≤ rawIndividualBranchReject ρ M N t := by
  obtain ⟨j, a, b⟩ := t
  unfold individualBranchReject rawIndividualBranchReject
  dsimp only
  split_ifs
  · exact avg_mono _ fun x _ =>
      legalize_comparison_le hρ (M.point x) (N.point x) 0 0 id id
  · refine avg_mono _ fun l _ => avg_mono _ fun x _ => ?_
    simp only [axisEvalPOVM, RawIndividualPlayer.legalize, mapOutcome_comp]
    exact legalize_comparison_le hρ (M.point x) (N.axis l j (x ∘ axisSplitEquiv j ∘ Sum.inr))
      0 0 id (rawAxisValue j x)
  · refine avg_mono _ fun l _ => avg_mono _ fun x _ => avg_mono _ fun v _ => ?_
    exact legalize_readout_le hρ (M.point x) (N.diagonal l j v
      (individualDiagRepresentative j x v)) 0 0 id
      (fun c => individualDiagonalWord (suffixDirection j v) c x)
  · refine avg_mono _ fun l _ => avg_mono _ fun x _ => ?_
    simp only [axisEvalPOVM, RawIndividualPlayer.legalize, mapOutcome_comp]
    exact legalize_comparison_le hρ (M.axis l j (x ∘ axisSplitEquiv j ∘ Sum.inr)) (N.point x)
      0 0 (rawAxisValue j x) id
  · refine avg_mono _ fun l _ => avg_mono _ fun x _ => ?_
    let y := x ∘ axisSplitEquiv j ∘ Sum.inr
    exact legalize_comparison_le hρ (M.axis l j y) (N.axis l j y) 0 0 id id
  · exact le_rfl
  · unfold individualDiagonalReject
    refine avg_mono _ fun l _ => avg_mono _ fun x _ => avg_mono _ fun v _ => ?_
    exact legalize_readout_le hρ (M.diagonal l j v (individualDiagRepresentative j x v))
      (N.point x) 0 0 (fun c => individualDiagonalWord (suffixDirection j v) c x) id
  · exact le_rfl
  · refine avg_mono _ fun l _ => avg_mono _ fun x _ => avg_mono _ fun v _ => ?_
    let y := individualDiagRepresentative j x v
    exact legalize_comparison_le hρ (M.diagonal l j v y) (N.diagonal l j v y) 0 0 id id

theorem individualVerifierReject_legalize_le {ρ : Density} (hρ : ρ.PosSemidef)
    (M : RawIndividualPlayer F I L ι m d) (N : RawIndividualPlayer F I L κ m d) :
    individualVerifierReject ρ M.legalize N.legalize ≤ rawIndividualVerifierReject ρ M N :=
  div_le_div_of_nonneg_right (sum_le_sum (fun t _ =>
    individualBranchReject_legalize_le hρ M N t)) (by positivity)

end RawSampler

end Papers.LowTotalDegree.Tuple
