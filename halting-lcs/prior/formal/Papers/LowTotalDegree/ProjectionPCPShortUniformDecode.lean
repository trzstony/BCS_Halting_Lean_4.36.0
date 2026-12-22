module

public import Papers.LowTotalDegree.ProjectionPCPShortVerifier
public import Papers.LowTotalDegree.BCSHalting.RecoveryDistance
import Mathlib.Tactic

/-! Decode the actual ordered uniform parity branch, keeping both decoded
measurements and their same-state consistency. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortUniformDecode

open Finset Matrix Cslib.Quantum StrategyMatrix
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open BCSHalting BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryTripleDesign
open scoped BigOperators ComplexOrder

variable {J F : Type} [Field F] [Algebra Bit F]

theorem entry_injective (p : OrderedPair J F) :
    Function.Injective (entry p) := by
  have h₀ := p.property
  have h₁ : p.val.1 ≠ sumPoint p.val.1 p.val.2 p.property := by
    intro h
    have hh := congrArg Subtype.val h
    change p.val.1.val = p.val.1.val + p.val.2.val at hh
    exact p.val.2.property (add_left_cancel (show p.val.1.val + p.val.2.val =
      p.val.1.val + 0 by simpa using hh.symm))
  have h₂ : p.val.2 ≠ sumPoint p.val.1 p.val.2 p.property := by
    intro h
    have hh := congrArg Subtype.val h
    change p.val.2.val = p.val.1.val + p.val.2.val at hh
    exact p.val.1.property (add_right_cancel (show p.val.1.val + p.val.2.val =
      0 + p.val.2.val by simpa using hh.symm))
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [entry]

open Classical in
def word (p : OrderedPair J F) (a : Fin 4) (x : Point J F) : Bit :=
  if h : ∃ i, entry p i = x then evenTriple a h.choose else 0

open Classical in
theorem word_at_entry (p : OrderedPair J F) (a : Fin 4) (i : Fin 3) :
    word p a (entry p i) = evenTriple a i := by
  have h : ∃ j, entry p j = entry p i := ⟨i, rfl⟩
  rw [word, dite_eq_left h, entry_injective p h.choose_spec]

theorem word_even (p : OrderedPair J F) (a : Fin 4) :
    even (block p.val.1 p.val.2) (word p a) := by
  rw [even_block _ p.property]
  change word p a (entry p 0) + word p a (entry p 1) = word p a (entry p 2)
  simpa only [word_at_entry] using (evenTriple_legal a).symm

variable [Fintype F] [Fintype J]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Classical in
def answerPOVM (p : OrderedPair J F) (A : POVM (Fin 4) ι) : POVM (Point J F → Bit) ι :=
  mapOutcome (word p) A

open Classical in
theorem answerPOVM_legal (p : OrderedPair J F) (A : POVM (Fin 4) ι)
    (g : Point J F → Bit) (h : ¬ even (block p.val.1 p.val.2) g) :
    (answerPOVM p A).effect g = 0 :=
  mapOutcome_effect_zero _ _ _ (fun a he => h (he ▸ word_even p a))

open Classical in
omit [Algebra Bit F] in
theorem ordered_card_eq :
    (Fintype.card (OrderedPair J F) : ℝ) = Design.denom (Point J F) := by
  let E : OrderedPair J F ≃ ↥(Design.pairs (Point J F)) :=
    Equiv.subtypeEquivRight (fun _ => ⟨fun h => mem_offDiag.mpr ⟨mem_univ _, mem_univ _, h⟩,
      fun h => (mem_offDiag.mp h).2.2⟩)
  rw [Fintype.card_congr E, Fintype.card_coe, offDiag_card, card_univ,
    Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, Design.denom]
  ring

open Classical in
def uniformLoss (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (A : OrderedPair J F → POVM (Fin 4) ι) (B : Point J F → POVM Bit κ) : ℝ :=
  𝔼 p : OrderedPair J F, 𝔼 k : Fin 3,
    MixedBlock.prob ρ (A p) (B (entry p k)) (fun a b => evenTriple a k ≠ b)

open Classical in
def wordFamily (A : OrderedPair J F → POVM (Fin 4) ι)
    (p : OrderedPair J F) : POVM (Point J F → Bit) ι :=
  answerPOVM p (A p)

open Classical in
theorem wordFamily_legal (A : OrderedPair J F → POVM (Fin 4) ι)
    (j : Point J F × Point J F) (h : j.1 ≠ j.2)
    (a : Point J F → Bit) (ha : ¬ even (block j.1 j.2) a) :
    (RecoveryPuncturedDesign.extendPOVM (wordFamily A) j).effect a = 0 := by
  simp only [RecoveryPuncturedDesign.extendPOVM, dite_eq_left h, wordFamily]
  exact answerPOVM_legal ⟨j, h⟩ (A ⟨j, h⟩) a ha

open Classical in
theorem loss_exact (hn : 2 < Fintype.card (J → F))
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    (A : OrderedPair J F → POVM (Fin 4) ι) (B : Point J F → POVM Bit κ) :
    MixedBlock.loss ρ (design (I := J) (F := F)).mass
      (conditioned design (RecoveryPuncturedDesign.extendPOVM (wordFamily A)) 0) B =
      uniformLoss ρ A B := by
  rw [ordered_loss (I := J) (F := F) (n := ι) (m := κ) hn ρ (wordFamily A) B]
  unfold uniformLoss
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
  rw [ordered_card_eq (J := J) (F := F)]
  refine congrArg (fun u : ℝ => u / Design.denom (Point J F)) (sum_congr rfl fun p _ => ?_)
  refine congrArg (fun u : ℝ => u / 3) (sum_congr rfl fun k _ => ?_)
  have hp := RecoveryDistance.prob_map hρ (A p) (B (entry p k)) (word p) id
    (fun f b => f (entry p k) ≠ b)
  simpa only [wordFamily, answerPOVM, mapOutcome_id, id_eq, word_at_entry] using hp

set_option maxHeartbeats 700000 in
-- The two packed decoders use the finite conditioned-measurement law.
open Classical in
theorem decode_uniform (hn : 2 < Fintype.card (J → F))
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (A : OrderedPair J F → POVM (Fin 4) ι) (B : Point J F → POVM Bit κ) :
    ∃ (P : POVM (Point J F → Bit) ι) (Q : POVM (Point J F → Bit) κ),
      EndToEnd.IsProjPOVM P ∧ EndToEnd.IsProjPOVM Q ∧
      (∀ w ∉ traceCode (I := J) (F := F), P.effect w = 0) ∧
      (∀ w ∉ traceCode (I := J) (F := F), Q.effect w = 0) ∧
      (𝔼 x : Point J F, MixedBlock.prob ρ P (B x) (fun w y => w x ≠ y)) ≤
        sharpBlockConstant 3 * uniformLoss ρ A B ∧
      MixedBlock.prob ρ P Q (fun w w' => w ≠ w') ≤ sharpBlockConstant 3 * uniformLoss ρ A B := by
  let E := RecoveryPuncturedDesign.extendPOVM (wordFamily A)
  have hm (j : Point J F × Point J F) (hj : j ∈ Design.pairs (Point J F)) (a : Point J F → Bit)
      (ha : ¬ even ((design (I := J) (F := F)).block j.1 j.2) a) : (E j).effect a = 0 :=
    wordFamily_legal A j (Finset.mem_offDiag.mp hj).2.2 a ha
  have hl := conditioned_legal (X := Point J F) (A := Point J F → Bit)
    (n := ι) design E 0 even hm
  obtain ⟨P, Q, hPj, hQj, hP, hQ, hPoint, hPair, _⟩ :=
    punctured_block_decode (I := J) (F := F) (n := ι) (m := κ) hn hρ hρ1
      (conditioned design E 0) B hl
  have hExact := loss_exact hn hρ A B
  change MixedBlock.loss ρ (design (I := J) (F := F)).mass (conditioned design E 0) B = _ at hExact
  rw [hExact] at hPoint hPair
  rw [← sum_div] at hPoint
  exact ⟨P, Q, hPj, hQj, hP, hQ, by simpa only [Fintype.expect_eq_sum_div_card] using hPoint, hPair⟩

end Papers.LowTotalDegree.ProjectionPCPShortUniformDecode
