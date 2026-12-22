import NativeHaltingLCSVerified
import Mathlib.Computability.Halting

set_option autoImplicit false

namespace HaltingLCS.NativeHaltingLCSSpecification
open Nat.Partrec (Code)
open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord)

/-- The exact machine predicate used in the released compiler is r.e. -/
theorem halts_re : REPred halts := by
  let U : ℕ × ℕ →. ℕ := fun p => (Denumerable.ofNat Code p.1).eval p.2
  have h : Partrec U :=
    Nat.Partrec.Code.eval_part.comp
      ((Primrec.ofNat (α := Code)).to_comp.comp Computable.fst) Computable.snd
  exact h.dom_re

/-- In particular the exact released input predicate is undecidable. -/
theorem halts_not_computable : ¬ ComputablePred halts := by
  intro h
  obtain ⟨_, h⟩ := h
  have h' := h.comp (Computable.encode.pair (Computable.const (0 : ℕ)) :
    Computable (fun c : Code => (Encodable.encode c, 0)))
  have he : ∀ c : Code, halts (Encodable.encode c, 0) ↔ (c.eval 0).Dom := by
    intro c
    simp [halts, Denumerable.ofNat_encode]
  let D : DecidablePred (fun c : Code => (c.eval 0).Dom) := fun c =>
    decidable_of_iff _ (he c)
  exact ComputablePred.halting_problem 0 ⟨D, h'.of_eq fun c => by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using he c⟩

open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets (encRaw)

/-- A fixed semidecider incurs only a fixed binary machine-index prefix.
The polynomial-time claim here uses the binary-natural language wire. -/
theorem re_halts_poly {P : ℕ → Prop} (hP : REPred P) :
    ∃ r : ℕ → RawInput, ComputableInPolyTime r encNat encRaw ∧
      ∀ x, halts (r x) ↔ P x := by
  have hg : Partrec (fun x => (Part.assert (P x) fun _ => Part.some ()).map (fun _ : Unit => (0 : ℕ))) :=
    Partrec.map hP (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  refine ⟨fun x => (Encodable.encode c,x), ?_, ?_⟩
  · exact (ComputableInPolyTime.const (Encodable.encode c)).prod (ComputableInPolyTime.id')
  · intro x
    simp [halts, Denumerable.ofNat_encode, hc, Part.assert]


open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition

/-- The concrete list problem with operator solutions is RE-hard on the
binary-natural source wire by a polynomial many-one promise reduction. -/
theorem operator_promise_reHard_nat {P : ℕ → Prop} (hP : REPred P) :
    ∃ f : ℕ → List FinalWord,
      ComputableInPolyTime f encNat (encList NativeRowEmitter.finalEncoding) ∧
      ∀ x, (∀ r ∈ f x, NativeFinalListGame.ValidEncodedRow r) ∧
      ∃ N : Nonempty (Fin (Decoded (f x)).length), let _ := N
        (P x → ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution (Decoded (f x)) d)) ∧
        (¬ P x → entangledValue (NativeFinalListGame.game (Decoded (f x))) ≤
          (9135/10000 : ℝ)) := by
  obtain ⟨f, hf, hspec⟩ := theorem_1_1
  obtain ⟨r, hr, h⟩ := re_halts_poly hP
  refine ⟨f ∘ r, hf.comp hr, ?_⟩
  intro x
  obtain ⟨hw, hn, hy, hz⟩ := hspec (r x)
  exact ⟨hw, hn, fun hx => hy ((h x).mpr hx), fun hx => hz (hx ∘ (h x).mp)⟩

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.halts_re
#print axioms HaltingLCS.NativeHaltingLCSSpecification.halts_not_computable

#print axioms HaltingLCS.NativeHaltingLCSSpecification.operator_promise_reHard_nat
