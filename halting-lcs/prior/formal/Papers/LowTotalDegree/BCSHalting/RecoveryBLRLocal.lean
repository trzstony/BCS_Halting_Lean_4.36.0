module

public import Papers.LowTotalDegree.BCSHalting.RecoveryBLRAnswer

/-! Apply the punctured block decoder to arbitrary ordered local row measurements. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryBLRAnswer

open Cslib.Quantum RecoveryPuncturedDesign RecoveryTripleDesign SampledComparisonGame Matrix
open scoped ComplexOrder
noncomputable section

local instance : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x = y)

variable {F n m : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

open Classical in
theorem ordered_word_legal
    (A : OrderedPair (Fin 2) F → POVM Answer n)
    (j : Point (Fin 2) F × Point (Fin 2) F) (h : j.1 ≠ j.2)
    (a : Point (Fin 2) F → ZMod 2) (ha : ¬ even (block j.1 j.2) a) :
    (extendPOVM (F := F) (I := Fin 2) (n := n)
      (fun p : OrderedPair (Fin 2) F => answerPOVM (F := F) (n := n) p (A p)) j).effect a = 0 := by
  simp only [extendPOVM, dite_eq_left h]
  exact answerPOVM_legal ⟨j, h⟩ (A ⟨j, h⟩) a ha

open Classical in
theorem ordered_decode (hn : 2 < Fintype.card (Fin 2 → F))
    {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (A : OrderedPair (Fin 2) F → POVM Answer n) (B : Point (Fin 2) F → POVM (ZMod 2) m) :
    ∃ P : POVM (Point (Fin 2) F → ZMod 2) n,
      EndToEnd.IsProjPOVM P ∧ (∀ w ∉ traceCode, P.effect w = 0) ∧
      (∑ x, MixedBlock.prob ρ P (B x) (fun w b => w x ≠ b) / Fintype.card (Point (Fin 2) F)) ≤
      sharpBlockConstant 3 *
        ((∑ p : OrderedPair (Fin 2) F,
          (∑ i : Fin 3, MixedBlock.prob ρ (answerPOVM p (A p)) (B (entry p i))
            (fun f b => f (entry p i) ≠ b)) / 3) / Design.denom (Point (Fin 2) F)) := by
  let M (p : OrderedPair (Fin 2) F) : POVM (Point (Fin 2) F → ZMod 2) n :=
    answerPOVM p (A p)
  let E (j : Point (Fin 2) F × Point (Fin 2) F) : POVM (Point (Fin 2) F → ZMod 2) n :=
    extendPOVM (F := F) (I := Fin 2) M j
  have hm (j : Point (Fin 2) F × Point (Fin 2) F)
      (hj : j ∈ Design.pairs (Point (Fin 2) F)) (a : Point (Fin 2) F → ZMod 2)
      (ha : ¬ even (design.block j.1 j.2) a) : (E j).effect a = 0 :=
    ordered_word_legal A j (Finset.mem_offDiag.mp hj).2.2 a ha
  have hlegal := conditioned_legal (X := Point (Fin 2) F) (A := Point (Fin 2) F → ZMod 2)
    (n := n) design E 0 even hm
  obtain ⟨P, _Q, hP, _, hs, _, hp, _, _⟩ :=
    punctured_block_decode (I := Fin 2) (F := F) (n := n) (m := m) hn hρ hρ1
      (conditioned design E 0) B hlegal
  have hloss := ordered_loss (I := Fin 2) (F := F) (n := n) (m := m) hn ρ M B
  exact ⟨P, hP, hs, hp.trans (le_of_eq (congrArg (sharpBlockConstant 3 * ·) hloss))⟩

open Classical in
omit [Algebra (ZMod 2) F] [CharP F 2] in
theorem ordered_card_eq :
    (Fintype.card (OrderedPair (Fin 2) F) : ℝ) = Design.denom (Point (Fin 2) F) := by
  let E : OrderedPair (Fin 2) F ≃ ↥(Design.pairs (Point (Fin 2) F)) :=
    Equiv.subtypeEquivRight (fun _ => ⟨fun h => Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _, h⟩, fun h => (Finset.mem_offDiag.mp h).2.2⟩)
  rw [Fintype.card_congr E, Fintype.card_coe, Finset.offDiag_card, Finset.card_univ,
    Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, Design.denom]
  ring

open Classical in
theorem ordered_decode_with_decEq [decF : DecidableEq F]
    (hn : 2 < Fintype.card (Fin 2 → F))
    {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (A : OrderedPair (Fin 2) F → POVM Answer n) (B : Point (Fin 2) F → POVM (ZMod 2) m) :
    ∃ P : POVM (Point (Fin 2) F → ZMod 2) n,
      EndToEnd.IsProjPOVM P ∧ (∀ w ∉ traceCode, P.effect w = 0) ∧
      (∑ x, MixedBlock.prob ρ P (B x) (fun w b => w x ≠ b) / Fintype.card (Point (Fin 2) F)) ≤
      sharpBlockConstant 3 *
        ((∑ p : OrderedPair (Fin 2) F,
          (∑ i : Fin 3, MixedBlock.prob ρ (answerPOVM p (A p)) (B (entry p i))
            (fun f b => f (entry p i) ≠ b)) / 3) / Design.denom (Point (Fin 2) F)) := by
  have hdec : decF = Classical.decEq F := Subsingleton.elim _ _
  subst decF
  exact ordered_decode hn hρ hρ1 A B

open Classical in
omit [Algebra (ZMod 2) F] [CharP F 2] in
theorem ordered_card_eq_with_decEq [decF : DecidableEq F] :
    (Fintype.card (OrderedPair (Fin 2) F) : ℝ) = Design.denom (Point (Fin 2) F) := by
  have hdec : decF = Classical.decEq F := Subsingleton.elim _ _
  subst decF
  exact ordered_card_eq

end

end Papers.LowTotalDegree.BCSHalting.RecoveryBLRAnswer
