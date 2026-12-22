module

public import Papers.LowTotalDegree.TupleIndividualMalformedSampler
public import Papers.LowTotalDegree.TupleIndividualRestoreBudget
import Mathlib.Tactic

/-! Restore the original point replies, including malformed strings, without
changing the individual-degree theorem's constant or the original state. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling Matrix Cslib.Quantum EndToEnd StrategyMatrix BCSHalting
open BCSHalting.RecoveryDistance (prob_mono prob_nonneg prob_map prob_union_le)
open scoped ComplexOrder

section Restore

variable {X W S ι κ : Type} [Fintype X] [Fintype W] [Fintype S] [DecidableEq S]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Restoring Bob's original answer adds only Bob's malformed point marginal. -/
theorem restore_point_right {ρ : Density} (hρ : ρ.PosSemidef) (G : POVM W ι)
    (A : X → POVM (Option S) ι) (B : X → POVM (Option S) κ) (f : X → W → S) (s₀ : S) :
    avg univ (fun x => MixedBlock.prob ρ G (B x) (fun w b => b ≠ some (f x w))) ≤
      avg univ (fun x => MixedBlock.prob ρ G (mapOutcome (fun b => b.getD s₀) (B x))
        (fun w b => b ≠ f x w)) +
      avg univ (fun x => MixedBlock.prob ρ (A x) (B x) (fun _ b => b = none)) := by
  classical
  have h (x : X) := prob_union_le hρ G (B x)
    (bad := fun w b => b ≠ some (f x w))
    (bad₁ := fun w b => b.getD s₀ ≠ f x w) (bad₂ := fun _ b => b = none)
    (fun w b he => by cases b <;> simp_all)
  have hv (x : X) := prob_map hρ G (B x) id (fun b => b.getD s₀)
    (fun w b => b ≠ f x w)
  have hr (x : X) : MixedBlock.prob ρ G (B x) (fun _ b => b = none) =
      MixedBlock.prob ρ (A x) (B x) (fun _ b => b = none) := by
    rw [right_mass, right_mass]
  simp only [mapOutcome_id, id_eq] at hv
  simp_rw [← hv, hr] at h
  rw [← avg_add]
  exact avg_mono _ fun x _ => h x

/-- Restoring Alice's original answer adds only Alice's malformed point marginal. -/
theorem restore_point_left {ρ : Density} (hρ : ρ.PosSemidef) (G : POVM W κ)
    (A : X → POVM (Option S) ι) (B : X → POVM (Option S) κ) (f : X → W → S) (s₀ : S) :
    avg univ (fun x => MixedBlock.prob ρ (A x) G (fun a w => a ≠ some (f x w))) ≤
      avg univ (fun x => MixedBlock.prob ρ (mapOutcome (fun a => a.getD s₀) (A x)) G
        (fun a w => a ≠ f x w)) +
      avg univ (fun x => MixedBlock.prob ρ (A x) (B x) (fun a _ => a = none)) := by
  classical
  have h (x : X) := prob_union_le hρ (A x) G
    (bad := fun a w => a ≠ some (f x w))
    (bad₁ := fun a w => a.getD s₀ ≠ f x w) (bad₂ := fun a _ => a = none)
    (fun a w he => by cases a <;> simp_all)
  have hv (x : X) := prob_map hρ (A x) G (fun a => a.getD s₀) id
    (fun a w => a ≠ f x w)
  have hl (x : X) : MixedBlock.prob ρ (A x) G (fun a _ => a = none) =
      MixedBlock.prob ρ (A x) (B x) (fun a _ => a = none) := by
    rw [left_event_marginal, left_event_marginal]
  simp only [mapOutcome_id, id_eq] at hv
  simp_rw [← hv, hl] at h
  rw [← avg_add]
  exact avg_mono _ fun x _ => h x

end Restore

section Actual

variable {F I L ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype L] [Nonempty L]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m d : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "Sym" => (I → F)
local notation "Word" => (Pt → Sym)
local notation "D" => ((m + 1) * d)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

omit [Nonempty I] [Nonempty L] in
/-- Each malformed point marginal costs at most (9\delta), with no extra
dimension factor: the point-point branch is repeated identically on every axis. -/
theorem rawIndividualPointBudget {ρ : Density} (hρ : ρ.PosSemidef)
    (M : RawIndividualPlayer F I L ι m d) (N : RawIndividualPlayer F I L κ m d) :
    let δ := rawIndividualVerifierReject ρ M N
    avg univ (fun x => MixedBlock.prob ρ (M.point x) (N.point x)
      (fun a _ => a = none)) ≤ 9 * δ ∧
    avg univ (fun x => MixedBlock.prob ρ (M.point x) (N.point x)
      (fun _ b => b = none)) ≤ 9 * δ := by
  let r := rawIndividualBranchReject ρ M N
  let p := avg univ
    (fun x => MixedBlock.prob ρ (M.point x) (N.point x) (parsedMismatch id id))
  have hr (j : Fin (m + 1)) : r (j, 0, 0) = p := by simp [r, p, rawIndividualBranchReject]
  obtain ⟨_, hp⟩ := individual_axis_point_budgets r (rawIndividualBranchReject_nonneg hρ M N)
    _ p (le_rfl : _ ≤ rawIndividualVerifierReject ρ M N) hr
  constructor
  · exact (avg_mono _ fun x _ => prob_mono hρ (M.point x) (N.point x)
      (fun _ _ he => Or.inl he)).trans hp
  · exact (avg_mono _ fun x _ => prob_mono hρ (M.point x) (N.point x)
      (fun _ _ he => Or.inr (Or.inl he))).trans hp

set_option maxHeartbeats 1600000 in
-- Same-state use of the labeled line extractor and full raw answer alphabets.
/-- Corollary on the original submitted replies. A malformed answer is never
equal to a tuple evaluation; defaults are used only for the internal proof. -/
theorem simultaneous_individual_degree_raw
    (hq : 2 * D + 1 ≤ Fintype.card F) {R : ℝ} (hR : 1 ≤ R)
    (hcl : EndToEnd.Classical (EndToEnd.code F (m + 1) D) lineLaw R)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : RawIndividualPlayer F I L ι m d) (N : RawIndividualPlayer F I L κ m d)
    (hM : ∀ l j y, IsProjPOVM (M.axis l j y)) (hN : ∀ x, IsProjPOVM (N.point x)) :
    let δ := rawIndividualVerifierReject ρ M N
    let K := sharpBlockConstant (6 * R)
    let bound := (756 * K + 252) * (m + 1 : ℕ) * δ
    ∃ GA : POVM Word ι, ∃ GB : POVM Word κ, IsProjPOVM GA ∧ IsProjPOVM GB ∧
      (∀ w, ¬IndividualTuple (d := d) (show D < Fintype.card F by omega) w →
        GA.effect w = 0 ∧ GB.effect w = 0) ∧
      avg univ (fun x => MixedBlock.prob ρ GA (N.point x)
        (fun w b => b ≠ some (w x))) ≤ bound ∧
      avg univ (fun x => MixedBlock.prob ρ (M.point x) GB
        (fun a w => a ≠ some (w x))) ≤ bound ∧
      MixedBlock.prob ρ GA GB (· ≠ ·) ≤ bound := by
  classical
  let A := M.legalize
  let B := N.legalize
  let δ := rawIndividualVerifierReject ρ M N
  let K := sharpBlockConstant (6 * R)
  let e := 18 * K * (m + 1 : ℕ) * δ
  let r := individualBranchReject ρ A B
  have hr := individualBranchReject_nonneg hρ A B
  have hδ : (∑ t, r t) / (9 * (m + 1 : ℕ)) ≤ δ :=
    individualVerifierReject_legalize_le hρ M N
  have hδ₀ : 0 ≤ δ := (div_nonneg (sum_nonneg fun t _ => hr t) (by positivity)).trans hδ
  have hpt (j : Fin (m + 1)) : r (j, 0, 0) =
      avg univ (fun x => MixedBlock.prob ρ (A.point x) (B.point x) (· ≠ ·)) := by
    simp [r, individualBranchReject]
  obtain ⟨ha, hp⟩ := individual_axis_point_budgets r hr δ _ hδ hpt
  have ha' : individualAxisLoss ρ A.axis B.point ≤ 9 * (m + 1 : ℕ) * δ := by
    simpa [r, individualAxisLoss, individualBranchReject] using ha
  have hDiag : labeledLineLoss ρ (individualDiagonalPOVM A.diagonal) B.point ≤ r (0, 2, 0) := by
    simpa only [r, individualBranchReject, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false, ite_true]
      using individualDiagonal_labeled_loss hρ A.diagonal B.point
  obtain ⟨P, Q, hP, hQ, _, hSupport, hOne, hBoth, _⟩ := simultaneous_diagonal_total_degree
    (by omega : 1 ≤ m + 1) hq hR hcl hρ hρ1 (individualDiagonalPOVM A.diagonal) B.point
    (individualDiagonalPOVM_legal A.diagonal) r hr hδ hDiag
  have he₁ : avg univ (fun x => MixedBlock.prob ρ P (B.point x)
      (fun w b => w x ≠ b)) ≤ e := by
    rw [avg, card_univ, Finset.sum_div]
    exact hOne.trans_eq (by dsimp [K, e]; ring)
  have he₂ : MixedBlock.prob ρ P Q (· ≠ ·) ≤ e := hBoth.trans_eq (by dsimp [K, e]; ring)
  obtain ⟨GA, GB, hGA, hGB, hsup, hL, hR', hG⟩ :=
    individual_degree_axis_before_restore hρ hq A.axis A.point B.point P Q
      (fun l j y => mapOutcome_isProj _ _ (hM l j y)) (fun x => mapOutcome_isProj _ _ (hN x))
      hP hQ hSupport hp he₁ he₂ ha'
  obtain ⟨hmM, hmN⟩ := rawIndividualPointBudget hρ M N
  change _ ≤ 9 * δ at hmM hmN
  have hL' := restore_point_right hρ GA M.point N.point (fun x w => w x) 0
  have hR'' := restore_point_left hρ GB M.point N.point (fun x w => w x) 0
  change _ ≤ avg univ (fun x => MixedBlock.prob ρ GA (B.point x) _) + _ at hL'
  change _ ≤ avg univ (fun x => MixedBlock.prob ρ (A.point x) GB _) + _ at hR''
  have hswap (x : Pt) : (fun (w : Word) (b : Sym) => b ≠ w x) = (fun w b => w x ≠ b) :=
    funext fun _ => funext fun _ => propext ne_comm
  simp only [hswap] at hL'
  have hdim : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
  have hδm := mul_le_mul_of_nonneg_right hdim hδ₀
  simp only [one_mul] at hδm
  have hKM : 0 ≤ K * (m + 1 : ℕ) * δ := by
    have hε := (prob_nonneg hρ P Q (· ≠ ·)).trans he₂
    dsimp [e] at hε
    nlinarith only [hε]
  refine ⟨GA, GB, hGA, hGB, hsup, ?_, ?_, ?_⟩
  all_goals change _ ≤ (756 * K + 252) * (m + 1 : ℕ) * δ
  · dsimp only [e] at hL
    nlinarith only [hL', hL, hmN, hδm, hδ₀, hKM]
  · dsimp only [e] at hR'
    nlinarith only [hR'', hR', hmM, hδm]
  · dsimp only [e] at hG
    nlinarith only [hG, hKM, hδ₀, hδm]

end Actual

end Papers.LowTotalDegree.Tuple
