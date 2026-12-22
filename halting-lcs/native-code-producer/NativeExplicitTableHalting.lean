import NativeFixedInterpreterBridge
import NativeTableInterpreterProgram

set_option autoImplicit false

namespace HaltingLCS.NativeExplicitTableHalting

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal ComputableInPolyTime
open NativeFixedInterpreterBridge NativeTableInterpreterCodec NativeTableSerializationPrimrec
open NativeActualRootPackets (RawInput encRaw)
open NativeHaltingLCSSpecification (Decoded halts)
open NativeRowSyntax (FinalWord)
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition

def tableInput (p : Desc × List Bool) : ℕ × ℕ := (pack (eDesc p.1), pack p.2)

theorem tableInput_polytime : ComputableInPolyTime tableInput (encPair eDesc encBits) encRaw :=
  (pack_polytime.comp ((of_eq (encIn := eDesc) (encOut := encBits) (f := fun d : Desc => eDesc d) (fun _ => rfl)).comp (fst eDesc encBits))).prod
    (pack_polytime.comp (snd eDesc encBits))

/-- This code represents the interpreter, not any of the varying input
transition tables. It occurs only as a single fixed compiler constant. -/
noncomputable def interpreterCode : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.mp program_partrec)

theorem interpreterCode_eval : interpreterCode.eval = program :=
  Classical.choose_spec (Nat.Partrec.Code.exists_code.mp program_partrec)

noncomputable def rawTable (p : Desc × List Bool) : RawInput :=
  raw interpreterCode (tableInput p)

theorem rawTable_polytime : ComputableInPolyTime rawTable (encPair eDesc encBits) encRaw :=
  (raw_polytime interpreterCode).comp tableInput_polytime

theorem rawTable_halts (p : Desc × List Bool) :
    halts (rawTable p) ↔ (p.1.eval (p.2.map Bool.toNat)).Dom := by
  rw [rawTable, raw_halts, interpreterCode_eval]
  exact program_correct p.1 p.2

theorem theorem_for_explicit_tables :
    ∃ f : (Desc × List Bool) → List FinalWord,
      ComputableInPolyTime f (encPair eDesc encBits) (encList NativeRowEmitter.finalEncoding) ∧
      ∀ p,
        (∀ r ∈ f p, NativeFinalListGame.ValidEncodedRow r) ∧
        ∃ N : Nonempty (Fin (Decoded (f p)).length), let _ := N
        (((p.1.eval (p.2.map Bool.toNat)).Dom) →
          ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution (Decoded (f p)) d)) ∧
        (¬ (p.1.eval (p.2.map Bool.toNat)).Dom →
          entangledValue (NativeFinalListGame.game (Decoded (f p))) ≤ (9135/10000 : ℝ)) := by
  obtain ⟨f, ht, hs⟩ := theorem_for_fixed_interpreter program program_partrec
  refine ⟨f ∘ tableInput, ht.comp tableInput_polytime, ?_⟩
  intro p
  simpa only [Function.comp_apply, tableInput, program_correct] using hs (tableInput p)

end HaltingLCS.NativeExplicitTableHalting

#print axioms HaltingLCS.NativeExplicitTableHalting.theorem_for_explicit_tables
