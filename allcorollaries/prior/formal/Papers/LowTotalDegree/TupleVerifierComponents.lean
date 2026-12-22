module

public import Papers.LowTotalDegree.TupleVerifierExtraction
public import Papers.LowTotalDegree.TupleFinishReseed
import Mathlib.Tactic

/-! The actual point and first two prediction questions supply the premisses
of the private reseeding theorem. Only supported words are used to identify
their polynomial labels; the effect of every unsupported word is zero. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix MvPolynomial EndToEnd StrategyMatrix DiagonalSampling Cslib.Quantum
open BCSHalting.RecoveryDistance (prob_mono prob_map pair_mass_nonneg)
open scoped ComplexOrder Kronecker

variable {F U X Y T ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype U]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {h d : ℕ}

local notation "Pt" => (Fin h → F)
local notation "Sym" => (AnswerIndex h → F)
local notation "Word" => (Pt → Sym)
local notation "Poly" => MvPolynomial (Fin h) F
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

open scoped Classical in
theorem prob_mono_supported {A B : Type} [Fintype A] [Fintype B]
    {ρ : Density} (hρ : ρ.PosSemidef) (M : POVM A ι) (N : POVM B κ) {bad worse : A → B → Prop}
    (he : ∀ a b, M.effect a ≠ 0 → N.effect b ≠ 0 → bad a b → worse a b) :
    MixedBlock.prob ρ M N bad ≤ MixedBlock.prob ρ M N worse := by
  unfold MixedBlock.prob
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases ha : M.effect a = 0
  · simp [ha]
  · by_cases hb : N.effect b = 0
    · simp [hb]
    · by_cases hbad : bad a b
      · simp [hbad, he a b ha hb hbad]
      · simp only [hbad, ite_false]
        split_ifs
        · exact pair_mass_nonneg hρ M N a b
        · exact le_rfl

noncomputable abbrev componentCode (hq : d < Fintype.card F) (i : Fin 5) (w : Word) : Poly :=
  tuplePolynomialLabel hq w (Sum.inl i)

noncomputable def pointComponent (B : U → Pt → POVM Sym κ) (i : Fin 5) (u : U) (z : Pt) :
    POVM F κ :=
  mapOutcome (fun b => b (Sum.inl i)) (B u z)

omit [Fintype U] in
theorem actual_point_component_le {ρ : Density} (hρ : ρ.PosSemidef)
    (hq : d < Fintype.card F)
    (P : U → POVM Word ι) (B : U → Pt → POVM Sym κ)
    (hSupport : ∀ u w, w ∉ tupleCode F (AnswerIndex h) h d → (P u).effect w = 0)
    (u : U) (z : Pt) (i : Fin 5) :
    MixedBlock.prob ρ (P u) (pointComponent B i u z)
      (fun w b => eval z (componentCode hq i w) ≠ b) ≤
      MixedBlock.prob ρ (P u) (B u z) (fun w b => w z ≠ b) := by
  classical
  have he := prob_map hρ (P u) (B u z) id (fun (b : Sym) => b (Sum.inl i))
    (fun w b => eval z (componentCode hq i w) ≠ b)
  rw [mapOutcome_id] at he
  rw [pointComponent, he]
  refine prob_mono_supported hρ _ _ fun w b hw _ hbad hyes => ?_
  apply hbad
  change eval z (componentCode hq i w) = b (Sum.inl i)
  rw [tuplePolynomialLabel_eval hq _ _ _ z, hyes]
  exact not_not.mp fun h => hw (hSupport u w h)

/-- An actual component of the extracted tuple and the actual Alice prediction
readout form a component of the private-reseeding proof. -/
noncomputable def actual_reseed_component {ρ : Density} (hρ : ρ.PosSemidef)
    (hq : d < Fintype.card F) (i : Fin 5) (P : U → POVM Word ι) (Q : U → POVM Word κ)
    (B : U → Pt → POVM Sym κ) (hB : ∀ u z, IsProjPOVM (B u z))
    (L : U → X) (R : X → Pt → POVM F ι) (hR : ∀ x z, IsProjPOVM (R x z)) (read : Poly → T)
    (hSupport : ∀ u w, w ∉ tupleCode F (AnswerIndex h) h d → (P u).effect w = 0) {ε a : ℝ}
    (hSame : avg univ (fun u => MixedBlock.prob ρ (P u) (Q u) (· ≠ ·)) ≤ ε)
    (hPoint : avg univ (fun u => avg univ (fun z =>
      MixedBlock.prob ρ (P u) (B u z) (fun w b => w z ≠ b))) ≤ ε)
    (hPrediction : avg univ (fun u => avg univ (fun z =>
      MixedBlock.prob ρ (R (L u) z) (pointComponent B i u z) (· ≠ ·))) ≤ a) :
    ReseedComponent (F := F) (d := d) (m := h) X T ρ P Q ε a where
  question := L
  polynomial := componentCode hq i
  degree w := tuplePolynomialLabel_degree hq w (Sum.inl i)
  decode := read
  bobPoint := pointComponent B i
  prediction := R
  bobProjective u z := mapOutcome_isProj _ _ (hB u z)
  predictionProjective := hR
  sameLoss := by
    refine le_trans ?_ hSame
    refine avg_mono univ fun u _ => ?_
    refine le_trans ?_ (le_of_eq (avg_const (univ_nonempty : (univ : Finset Pt).Nonempty) _))
    refine avg_mono univ fun z _ => ?_
    exact prob_mono hρ _ _ (fun _ _ hbad e => hbad (congrArg (fun w =>
      eval z (componentCode hq i w)) e))
  pointLoss := le_trans
    (avg_mono _ fun u _ => avg_mono _ fun z _ => actual_point_component_le hρ hq P B hSupport u z i)
    hPoint
  predictionLoss := hPrediction

/-- The two first predictions expose their corresponding original question
and the specified address block, as required by the seed comparison. -/
noncomputable def firstPrediction (L : FiveLayout (Fin h))
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι) (x : X) (z : Pt) : POVM F ι :=
  mapOutcome readPrediction (M (AliceView.left x (z ∘ L.address 0)))

noncomputable def secondPrediction (L : FiveLayout (Fin h))
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι) (y : Y) (z : Pt) : POVM F ι :=
  mapOutcome readPrediction (M (AliceView.right y (z ∘ L.address 1)))

theorem first_prediction_loss_eq (ρ : Density) (hρ : ρ.PosSemidef) (L : FiveLayout (Fin h))
    (L₁ : U → X) (L₂ : U → Y) (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (B : U → Pt → POVM Sym κ) :
    avg univ (fun u => avg univ (fun z =>
      MixedBlock.prob ρ (firstPrediction L M (L₁ u) z) (pointComponent B 0 u z) (· ≠ ·))) =
      verifierPredictionLoss ρ L L₁ L₂ M B 0 := by
  unfold verifierPredictionLoss
  refine congrArg (avg (univ : Finset U)) (funext fun u => ?_)
  refine congrArg (avg (univ : Finset Pt)) (funext fun z => ?_)
  let P := firstPrediction L M (L₁ u) z
  have he := prob_map hρ P (B u z) id (fun b : Sym => b (Sum.inl 0)) (· ≠ ·)
  rw [mapOutcome_id] at he
  simp only [verifierPrediction, predictionView_left, pointComponent]
  exact he

theorem second_prediction_loss_eq (ρ : Density) (hρ : ρ.PosSemidef) (L : FiveLayout (Fin h))
    (L₁ : U → X) (L₂ : U → Y) (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (B : U → Pt → POVM Sym κ) :
    avg univ (fun u => avg univ (fun z =>
      MixedBlock.prob ρ (secondPrediction L M (L₂ u) z) (pointComponent B 1 u z) (· ≠ ·))) =
      verifierPredictionLoss ρ L L₁ L₂ M B 1 := by
  unfold verifierPredictionLoss
  refine congrArg (avg (univ : Finset U)) (funext fun u => ?_)
  refine congrArg (avg (univ : Finset Pt)) (funext fun z => ?_)
  let P := secondPrediction L M (L₂ u) z
  have he := prob_map hρ P (B u z) id (fun b : Sym => b (Sum.inl 1)) (· ≠ ·)
  rw [mapOutcome_id] at he
  simp only [verifierPrediction, predictionView_right, pointComponent]
  exact he

end Papers.LowTotalDegree.Tuple
