module

public import Papers.LowTotalDegree.TupleVerifierLineBridge
public import Papers.LowTotalDegree.TupleSeedExtraction
public import Papers.LowTotalDegree.TupleDecodeComposition
import Mathlib.Tactic

/-! The actual eight-way verifier's rejection budgets. These connect the wire
questions, malformed-answer checks, and unchanged state to the prediction and
line-comparison quantities used by the soundness proof. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix EndToEnd Cslib.Quantum StrategyMatrix DiagonalSampling
open BCSHalting.RecoveryDistance (prob_mono prob_nonneg prob_map)
open scoped ComplexOrder Kronecker

variable {F U X Y ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype U]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {h d s : ℕ}

local notation "Pt" => (Fin h → F)
local notation "Sym" => (AnswerIndex h → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Independent sampling of the seed, point and direction at a fixed tag. -/
noncomputable def fiveBranchReject (ρ : Density) (L : FiveLayout (Fin h))
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (B : U → Pt → POVM Sym κ) (t : Fin 8) : ℝ :=
  avg univ (fun u : U => avg univ (fun z : Pt => avg univ (fun v : Pt =>
    MixedBlock.prob ρ (M (fiveAliceQuestion L L₁ L₂ u z v t)) (B u z)
      (fun a b => ¬fiveAccept L G u z v t a b))))

/-- In the full strategy experiment the three tag bits are independent uniform bits. -/
noncomputable def fiveVerifierReject (ρ : Density) (L : FiveLayout (Fin h))
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (B : U → Pt → POVM Sym κ) : ℝ :=
  (∑ t, fiveBranchReject ρ L G L₁ L₂ M B t) / 8

theorem fiveBranchReject_nonneg {ρ : Density} (hρ : ρ.PosSemidef) (L : FiveLayout (Fin h))
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (B : U → Pt → POVM Sym κ) (t : Fin 8) : 0 ≤ fiveBranchReject ρ L G L₁ L₂ M B t :=
  avg_nonneg _ fun _ _ => avg_nonneg _ fun _ _ => avg_nonneg _ fun _ _ => prob_nonneg hρ _ _ _

/-- Left-marginal independence, in matrix notation with Bob as the retained party. -/
noncomputable def rightEvent (ρ : Density) (B : POVM Sym κ) (bad : Sym → Prop) : ℝ := by
  classical
  exact ∑ b, if bad b then (((1 : Matrix ι ι ℂ) ⊗ₖ B.effect b) * ρ).trace.re else 0

omit [Field F] [DecidableEq F] in
theorem rightEvent_eq {A : Type} [Fintype A] (ρ : Density) (M : POVM A ι)
    (B : POVM Sym κ) (bad : Sym → Prop) :
    MixedBlock.prob ρ M B (fun _ b => bad b) = rightEvent ρ B bad := by
  classical
  unfold MixedBlock.prob rightEvent
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : bad b
  · simp only [h, ite_true, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul]
    have he : (∑ a, M.effect a ⊗ₖ B.effect b) = (∑ a, M.effect a) ⊗ₖ B.effect b := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    rw [he, M.sum_effect]
  · simp [h]

/-- The actual identity failure on Bob's submitted field values. -/
noncomputable def verifierIdentityLoss (ρ : Density) (L : FiveLayout (Fin h))
    (G : U → CircuitCheck (Fin h) s) (B : U → Pt → POVM Sym κ) : ℝ :=
  avg univ (fun u => avg univ (fun z => rightEvent ρ (B u z) (fun b => ¬identityAt L (G u) z b)))

theorem verifierIdentity_le_branch {ρ : Density} (hρ : ρ.PosSemidef) (L : FiveLayout (Fin h))
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (B : U → Pt → POVM Sym κ) (t : Fin 8) :
    verifierIdentityLoss ρ L G B ≤ fiveBranchReject ρ L G L₁ L₂ M B t := by
  refine avg_mono _ fun u _ => avg_mono _ fun z _ => ?_
  rw [← avg_const (univ_nonempty : (univ : Finset Pt).Nonempty)
    (rightEvent ρ (B u z) (fun b => ¬identityAt L (G u) z b))]
  refine avg_mono _ fun v _ => ?_
  rw [← rightEvent_eq ρ (M (fiveAliceQuestion L L₁ L₂ u z v t)) (B u z)]
  exact prob_mono hρ _ _ (fun _ _ hbad haccept => hbad haccept.1)

/-- The raw line comparison from the coefficient-wire verifier, as used for
same-state tuple recovery, costs no more than the full tag-zero rejection. -/
theorem verifierLineLoss_le_branch {ρ : Density} (hρ : ρ.PosSemidef) (L : FiveLayout (Fin h))
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (B : U → Pt → POVM Sym κ) :
    avg univ (fun u => labeledLineLoss ρ (verifierLinePOVM L M u) (B u)) ≤
      fiveBranchReject ρ L G L₁ L₂ M B 0 := by
  classical
  refine avg_mono _ fun u _ => avg_mono _ fun z _ => avg_mono _ fun v _ => ?_
  by_cases hv : v = 0
  · rw [ite_eq_left hv]
    exact prob_nonneg hρ _ _ _
  · rw [ite_eq_right hv, verifierLine_question_exact L L₁ L₂ u z v hv]
    let A := M (AliceView.line u v (visibleLineAnchor (line z v) v))
    have he := prob_map hρ A (B u z) (lineWireWord v) id (fun (g : Pt → Sym) b => g z ≠ b)
    rw [mapOutcome_id] at he
    change MixedBlock.prob ρ (mapOutcome (lineWireWord v) A) (B u z)
      (fun g b => g z ≠ b) ≤ _
    rw [he]
    exact prob_mono hρ _ _ (fun a b hm hacc => hm (lineWireWord_matches_of_check z v hv a b hacc.2))

/-- If the prediction constructor is malformed we output a fixed zero. -/
def readPrediction : FiveAnswer F h d → F
  | .predict b => b
  | _ => 0

omit [Fintype F] in
theorem readPrediction_of_check (z v : Pt) (i : Fin 5) (a : FiveAnswer F h d) (b : Sym)
    (hgood : fiveComparison z v (predictionTag i) a b) : readPrediction a = b (Sum.inl i) := by
  have hne : predictionTag i ≠ 0 := by
    intro e
    have he := congrArg Fin.val e
    change i.val + 1 = 0 at he
    omega
  have hle : (predictionTag i).val ≤ 5 := by change i.val + 1 ≤ 5; omega
  unfold fiveComparison at hgood
  simp only [dite_eq_right hne, dite_eq_left hle] at hgood
  have he : (⟨(predictionTag i).val - 1, by change i.val + 1 - 1 < 5; omega⟩ : Fin 5) = i :=
    Fin.ext (by change i.val + 1 - 1 = i.val; omega)
  cases a with
  | line _ => exact False.elim hgood
  | dummy => exact False.elim hgood
  | predict q => simpa only [readPrediction, he] using hgood

/-- The five actual prediction measurements, with legal field-value output. -/
noncomputable def verifierPrediction (L : FiveLayout (Fin h)) (L₁ : U → X) (L₂ : U → Y)
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι) (i : Fin 5) (u : U) (z : Pt) :
    POVM F ι :=
  mapOutcome readPrediction (M (predictionView L₁ L₂ i u (z ∘ L.address i)))

noncomputable def verifierPredictionLoss (ρ : Density) (L : FiveLayout (Fin h))
    (L₁ : U → X) (L₂ : U → Y) (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (B : U → Pt → POVM Sym κ) (i : Fin 5) : ℝ :=
  avg univ (fun u => avg univ (fun z => MixedBlock.prob ρ (verifierPrediction L L₁ L₂ M i u z)
    (B u z) (fun a b => a ≠ b (Sum.inl i))))

theorem verifierPrediction_le_branch {ρ : Density} (hρ : ρ.PosSemidef) (L : FiveLayout (Fin h))
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (B : U → Pt → POVM Sym κ) (i : Fin 5) :
    verifierPredictionLoss ρ L L₁ L₂ M B i ≤
      fiveBranchReject ρ L G L₁ L₂ M B (predictionTag i) := by
  classical
  refine avg_mono _ fun u _ => avg_mono _ fun z _ => ?_
  let A := M (predictionView L₁ L₂ i u (z ∘ L.address i))
  let p := MixedBlock.prob ρ (mapOutcome readPrediction A) (B u z) (fun a b => a ≠ b (Sum.inl i))
  change p ≤ _
  rw [← avg_const (univ_nonempty : (univ : Finset Pt).Nonempty) p]
  refine avg_mono _ fun v _ => ?_
  rw [fiveAliceQuestion_prediction L L₁ L₂ u z v i]
  have he := prob_map hρ A (B u z) readPrediction id (fun (a : F) b => a ≠ b (Sum.inl i))
  rw [mapOutcome_id] at he
  unfold p
  rw [he]
  exact prob_mono hρ _ _ (fun a b hm hacc => hm (readPrediction_of_check z v i a b hacc.2))

/-- All three source budgets, now for the submitted wire answers of the actual verifier. -/
theorem fiveVerifier_actual_budgets {ρ : Density} (hρ : ρ.PosSemidef) (L : FiveLayout (Fin h))
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (B : U → Pt → POVM Sym κ) :
    verifierIdentityLoss ρ L G B ≤ fiveVerifierReject ρ L G L₁ L₂ M B ∧
    avg univ (fun u => labeledLineLoss ρ (verifierLinePOVM L M u) (B u)) ≤
      8 * fiveVerifierReject ρ L G L₁ L₂ M B ∧
    (∑ i, verifierPredictionLoss ρ L L₁ L₂ M B i) ≤ 8 * fiveVerifierReject ρ L G L₁ L₂ M B :=
  eight_branch_budget (fiveBranchReject_nonneg hρ L G L₁ L₂ M B) le_rfl
    (verifierIdentity_le_branch hρ L G L₁ L₂ M B)
    (verifierLineLoss_le_branch hρ L G L₁ L₂ M B)
    (verifierPrediction_le_branch hρ L G L₁ L₂ M B)

end Papers.LowTotalDegree.Tuple
