module

public import Papers.LowTotalDegree.DiagonalUpper
public import Papers.LowTotalDegree.MixedBlockSoundness
import Mathlib.Tactic

/-! The diagonal-sampling upper bound for mixed states on the original spaces. -/

@[expose] public section

namespace Papers.LowTotalDegree.DiagonalSampling

open Matrix Finset Cslib.Quantum EndToEnd
open scoped MatrixOrder ComplexOrder Kronecker

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Pt" => (Fin m → F)
local notation "Word" => (Pt → F)
local notation "D" => Matrix (ι × κ) (ι × κ) ℂ

/-- The measurements in all three checks and their shared, normalized density operator. -/
structure MixedStrategy (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ)
    (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  state : Matrix (ι × κ) (ι × κ) ℂ
  pos_state : state.PosSemidef
  trace_state : state.trace = 1
  aliceLine : Finset (Fin m → F) → POVM ((Fin m → F) → F) ι
  bobLine : Finset (Fin m → F) → POVM ((Fin m → F) → F) κ
  alicePoint : (Fin m → F) → POVM F ι
  bobPoint : (Fin m → F) → POVM F κ

/-- All error probabilities use the original mixed state. -/
noncomputable def MixedStrategy.loss (St : MixedStrategy F m ι κ) : ℝ :=
  (diagAvg (fun S x => MixedBlock.prob St.state (St.aliceLine S) (St.bobPoint x)
        (fun g b => g x ≠ b)) +
    diagAvg (fun S x => MixedBlock.prob St.state (St.alicePoint x) (St.bobLine S)
        (fun a h => a ≠ h x)) +
    avg univ (fun x => MixedBlock.prob St.state (St.alicePoint x) (St.bobPoint x)
        (fun a b => a ≠ b))) / 3

def MixedStrategy.Legal (St : MixedStrategy F m ι κ) (d : ℕ) : Prop :=
  ∀ x v : Pt, ∀ g : Word, ¬ EndToEnd.Legal (code F m d) (line x v) g →
    (St.aliceLine (line x v)).effect g = 0 ∧ (St.bobLine (line x v)).effect g = 0

def MixedStrategy.ExperimentBounds (St : MixedStrategy F m ι κ) (P : POVM Word ι)
    (Q : POVM Word κ) (K : ℝ) : Prop :=
    MixedBlock.prob St.state P Q (fun p q => p ≠ q) ≤ K ∧
    avg univ (fun x => MixedBlock.prob St.state P (St.bobPoint x) (fun p b => p x ≠ b)) ≤ K ∧
    avg univ (fun x => MixedBlock.prob St.state (St.alicePoint x) Q (fun a q => a ≠ q x)) ≤ K ∧
    diagAvg (fun S _ => MixedBlock.prob St.state (St.aliceLine S) Q
      (fun g q => ∃ z ∈ S, g z ≠ q z)) ≤ K ∧
    diagAvg (fun S _ => MixedBlock.prob St.state P (St.bobLine S)
      (fun p h => ∃ z ∈ S, p z ≠ h z)) ≤ K

/-- The original measurements, original state, and fixed absolute bound requested by the
mixed-state version of Corollary 5.1. -/
def MixedStrategy.FiveBounds (St : MixedStrategy F m ι κ) (d : ℕ) (K : ℝ) : Prop :=
  ∃ (P : POVM Word ι) (Q : POVM Word κ),
    IsProjPOVM P ∧ IsProjPOVM Q ∧ (∀ w ∉ code F m d, P.effect w = 0) ∧
    (∀ w ∉ code F m d, Q.effect w = 0) ∧ St.ExperimentBounds P Q K

namespace MixedStrategy

/-- The auxiliary purification is used only for bounding events, never for returning a
predictor on an enlarged space. -/
noncomputable def purify (St : MixedStrategy F m ι κ) : Strategy F m (ι × (ι × κ)) κ where
  state := Dilation.hs (MixedPurification.stack (MixedDensity.column St.pos_state))
  norm_state := MixedPurification.stack_norm _ ((MixedDensity.column_trace St.pos_state).trans
    St.trace_state)
  aliceLine S := MixedPurification.lift (St.aliceLine S)
  bobLine := St.bobLine
  alicePoint x := MixedPurification.lift (St.alicePoint x)
  bobPoint := St.bobPoint

theorem purify_event (St : MixedStrategy F m ι κ) {A B : Type} [Fintype A] [Fintype B]
    (M : POVM A ι) (N : POVM B κ) (bad : A → B → Prop) :
    pr St.purify.state (MixedPurification.lift (e := ι × κ) M) N bad =
      MixedBlock.prob St.state M N bad := by
  exact (MixedPurification.pr_stack _ M N bad).trans
    (MixedDensity.column_event St.pos_state M N bad)

lemma purify_loss (St : MixedStrategy F m ι κ) : St.purify.loss = St.loss := by
  unfold Strategy.loss MixedStrategy.loss
  change (diagAvg (fun S x => pr St.purify.state (MixedPurification.lift (St.aliceLine S))
      (St.bobPoint x) _) +
    diagAvg (fun S x => pr St.purify.state (MixedPurification.lift (St.alicePoint x))
      (St.bobLine S) _) +
    avg univ (fun x => pr St.purify.state (MixedPurification.lift (St.alicePoint x))
      (St.bobPoint x) _)) / 3 = _
  simp only [St.purify_event]

lemma lift_effect_zero {A : Type} [Fintype A] (M : POVM A ι) {a : A} (h : M.effect a = 0) :
    (MixedPurification.lift (e := ι × κ) M).effect a = 0 := by
  change M.effect a ⊗ₖ (1 : Matrix (ι × κ) (ι × κ) ℂ) = 0
  rw [h]
  ext p q
  simp

lemma purify_legal (St : MixedStrategy F m ι κ) (h : St.Legal d) : St.purify.Legal d := by
  intro x v g hg
  exact ⟨lift_effect_zero _ (h x v g hg).1, (h x v g hg).2⟩

lemma mixed_event_nonneg (St : MixedStrategy F m ι κ) {A B : Type} [Fintype A] [Fintype B]
    (M : POVM A ι) (N : POVM B κ) (bad : A → B → Prop) :
    0 ≤ MixedBlock.prob St.state M N bad := by
  rw [← St.purify_event M N bad]
  exact event_nonneg _ _ _ _

lemma line_loss (St : MixedStrategy F m ι κ) :
    MixedBlock.loss St.state lineLaw St.aliceLine St.bobPoint =
      uniformLineAvg (fun S x => MixedBlock.prob St.state (St.aliceLine S) (St.bobPoint x)
        (fun g b => g x ≠ b)) := by
  unfold MixedBlock.loss uniformLineAvg
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  simp only [FilterIteration.queryWeight]
  rw [← sum_subset (subset_univ S) (fun x _ hx => by simp [hx]), avg,
    div_eq_mul_inv (∑ x ∈ S, _) _, Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun x hx => by simp only [hx, ite_true, div_eq_mul_inv]; ring

end MixedStrategy

/-- The full diagonal upper bound for a mixed strategy, preserving the original state and both
original spaces. The fixed-predictor event proof is checked on a purification only after the
mixed-state line theorem has constructed the predictors on their actual spaces. -/
theorem diagonal_mixed_upper_improved (St : MixedStrategy F m ι κ) (hm : 0 < m)
    (hq : 2 * d + 1 ≤ Fintype.card F) {K δ : ℝ} (hK : 0 ≤ K)
    (hDecode : (∀ S : Finset Pt, lineLaw S ≠ 0 → ∀ g,
      ¬EndToEnd.Legal (code F m d) S g → (St.aliceLine S).effect g = 0) →
      MixedBlock.ThreeBounds St.state (code F m d) lineLaw St.aliceLine St.bobPoint K
        (MixedBlock.loss St.state lineLaw St.aliceLine St.bobPoint))
    (hLegal : St.Legal d) (hLoss : St.loss ≤ δ) :
    St.FiveBounds d (min 1 ((36 + 72 * K) * m * δ)) := by
  classical
  let gB (S : Finset Pt) (x : Pt) :=
    MixedBlock.prob St.state (St.aliceLine S) (St.bobPoint x) (fun g b => g x ≠ b)
  let aH (S : Finset Pt) (x : Pt) :=
    MixedBlock.prob St.state (St.alicePoint x) (St.bobLine S) (fun a h => a ≠ h x)
  let aB (x : Pt) :=
    MixedBlock.prob St.state (St.alicePoint x) (St.bobPoint x) (fun a b => a ≠ b)
  have hH0 : 0 ≤ diagAvg aH := diagAvg_nonneg fun _ _ => St.mixed_event_nonneg _ _ _
  have hA0 : 0 ≤ avg univ aB := avg_nonneg _ fun _ _ => St.mixed_event_nonneg _ _ _
  have hGB : diagAvg gB ≤ 3 * δ := by
    change (diagAvg gB + diagAvg aH + avg univ aB) / 3 ≤ δ at hLoss
    linarith
  have hLeg : ∀ S : Finset Pt, lineLaw S ≠ 0 → ∀ g,
      ¬ EndToEnd.Legal (code F m d) S g → (St.aliceLine S).effect g = 0 := by
    intro S hS g hg
    have h : S ∈ (lines : Finset (Finset Pt)) := by
      by_contra hn; simp [lineLaw, hn] at hS
    obtain ⟨x,v,_,rfl⟩ := mem_lines.mp h
    exact (hLegal x v g hg).1
  obtain ⟨P, Q, hP, hQ, hPc, hQc, hPB, hPQ, _⟩ :=
    hDecode hLeg
  let L : ℝ := 6 * K * m * δ
  have hline : MixedBlock.loss St.state lineLaw St.aliceLine St.bobPoint ≤ 6 * m * δ := by
    have ht := line_error_from_diagonal hm gB (fun _ _ => St.mixed_event_nonneg _ _ _)
    have hg := mul_le_mul_of_nonneg_left hGB (by positivity : (0 : ℝ) ≤ 2 * m)
    rw [St.line_loss]
    change uniformLineAvg gB ≤ _
    linarith
  have hKL : K * MixedBlock.loss St.state lineLaw St.aliceLine St.bobPoint ≤ L := by
    have H := mul_le_mul_of_nonneg_left hline hK
    dsimp only [L]
    linarith
  let P' := MixedPurification.lift (e := ι × κ) P
  have hLP : ∀ w ∉ code F m d, P'.effect w = 0 := fun w hw =>
    MixedStrategy.lift_effect_zero P (hPc w hw)
  have hP' : avg univ (fun x => pr St.purify.state P' (St.purify.bobPoint x)
      (fun p b => p x ≠ b)) ≤ L := by
    apply le_trans ?_ hKL
    change avg univ (fun x => pr St.purify.state (MixedPurification.lift P)
      (St.bobPoint x) (fun p b => p x ≠ b)) ≤ _
    simp only [St.purify_event]
    simpa only [avg, card_univ, ← Finset.sum_div] using hPB
  have hPQ' : pr St.purify.state P' Q (fun p q => p ≠ q) ≤ L := by
    change pr St.purify.state (MixedPurification.lift P) Q (fun p q => p ≠ q) ≤ _
    rw [St.purify_event]
    exact hPQ.trans hKL
  have hLoss' : St.purify.loss ≤ δ := by
    rw [St.purify_loss]
    exact hLoss
  have H := diagonal_bounds_of_predictors_improved St.purify hm hq hK (St.purify_legal hLegal)
    hLoss' P' Q hLP hQc hP' hPQ'
  refine ⟨P,Q,hP,hQ,hPc,hQc,?_⟩
  unfold Strategy.ExperimentBounds at H
  rcases H with ⟨h₁,h₂,h₃,h₄,h₅⟩
  have h₃' : avg univ (fun x => pr St.purify.state (MixedPurification.lift (St.alicePoint x))
      Q (fun a q => a ≠ q x)) ≤ _ := h₃
  have h₄' : diagAvg (fun S _ => pr St.purify.state (MixedPurification.lift (St.aliceLine S))
      Q (fun g q => ∃ z ∈ S, g z ≠ q z)) ≤ _ := h₄
  change avg univ (fun x => pr St.purify.state (MixedPurification.lift P)
    (St.bobPoint x) (fun p b => p x ≠ b)) ≤ _ at h₂
  change diagAvg (fun S _ => pr St.purify.state (MixedPurification.lift P) (St.bobLine S)
    (fun p h => ∃ z ∈ S, p z ≠ h z)) ≤ _ at h₅
  exact ⟨by simpa only [P', St.purify_event] using h₁,
    by simpa only [St.purify_event] using h₂,
    by simpa only [St.purify_event] using h₃',
    by simpa only [St.purify_event] using h₄',
    by simpa only [St.purify_event] using h₅⟩

/-- The manuscript cap is a consequence of the stronger, short-chain upper bound. -/
theorem diagonal_mixed_upper_const (St : MixedStrategy F m ι κ) (hm : 0 < m)
    (hq : 2 * d + 1 ≤ Fintype.card F) {K δ : ℝ} (hK : 0 ≤ K)
    (hDecode : (∀ S : Finset Pt, lineLaw S ≠ 0 → ∀ g,
      ¬EndToEnd.Legal (code F m d) S g → (St.aliceLine S).effect g = 0) →
      MixedBlock.ThreeBounds St.state (code F m d) lineLaw St.aliceLine St.bobPoint K
        (MixedBlock.loss St.state lineLaw St.aliceLine St.bobPoint))
    (hLegal : St.Legal d) (hLoss : St.loss ≤ δ) :
    St.FiveBounds d (min 1 ((72 + 252 * K) * m * δ)) := by
  have h := diagonal_mixed_upper_improved St hm hq hK hDecode hLegal hLoss
  have hδ : 0 ≤ δ := by
    have hg : 0 ≤ diagAvg (fun S x => MixedBlock.prob St.state (St.aliceLine S) (St.bobPoint x)
        (fun g b => g x ≠ b)) := diagAvg_nonneg fun _ _ => St.mixed_event_nonneg _ _ _
    have hh : 0 ≤ diagAvg (fun S x => MixedBlock.prob St.state (St.alicePoint x) (St.bobLine S)
        (fun a b => a ≠ b x)) := diagAvg_nonneg fun _ _ => St.mixed_event_nonneg _ _ _
    have hp : 0 ≤ avg univ (fun x => MixedBlock.prob St.state (St.alicePoint x) (St.bobPoint x)
        (fun a b => a ≠ b)) := avg_nonneg _ fun _ _ => St.mixed_event_nonneg _ _ _
    unfold MixedStrategy.loss at hLoss
    linarith
  have hc : min 1 ((36 + 72 * K) * m * δ) ≤ min 1 ((72 + 252 * K) * m * δ) := by
    apply min_le_min_left
    gcongr <;> norm_num
  rcases h with ⟨P,Q,hP,hQ,hPc,hQc,h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨P,Q,hP,hQ,hPc,hQc,h₁.trans hc,h₂.trans hc,h₃.trans hc,h₄.trans hc,h₅.trans hc⟩

/-- The full diagonal upper bound for a mixed strategy, preserving the original state and both
original spaces. The fixed-predictor event proof is checked on a purification only after the
mixed-state line theorem has constructed the predictors on their actual spaces. -/
theorem diagonal_mixed_upper (St : MixedStrategy F m ι κ) (hm : 0 < m)
    (hq : 2 * d + 1 ≤ Fintype.card F) {R δ : ℝ} (hR : 1 ≤ R)
    (hCl : EndToEnd.Classical (code F m d) lineLaw R)
    (hLegal : St.Legal d) (hLoss : St.loss ≤ δ) :
    St.FiveBounds d (min 1 ((72 + 252 * blockConstant R) * m * δ)) := by
  let G := MixedBlock.canonicalGame (Sig := F) (lineLaw_isPairLaw (F := F) (m := m) hm)
  refine diagonal_mixed_upper_const St hm hq (blockConstant_nonneg hR) ?_ hLegal hLoss
  exact MixedBlock.line_soundness St.pos_state St.trace_state F m d hm hq R hR hCl
    G (MixedBlock.canonicalGame_isBlockGame _) St.aliceLine St.bobPoint

end Papers.LowTotalDegree.DiagonalSampling
