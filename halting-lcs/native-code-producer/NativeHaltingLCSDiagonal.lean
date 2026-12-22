import NativeHaltingLCSStatement
import Papers.LowTotalDegree.BCSHalting.NonhyperlinearWireGroup

set_option autoImplicit false

namespace HaltingLCS.NativeHaltingLCSSpecification

open Nat.Partrec (Code)
open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord)
open Papers.LowTotalDegree.BCSHalting
open NonhyperlinearWireGroup
open QuantumParallelRepetition (entangledValue)

/-- The diagonal step for the literal compiler output, once the computable
solution-group presentation and the positive reflection homomorphism are
supplied by the caller. -/
theorem diagonal_output (f : RawInput → List FinalWord) (hf : Correct f)
    (wire : List FinalWord → List NumericWireCode.RowCode)
    (hw : Computable (fun c : Code => wire (f (Encodable.encode c, 0))))
    (hmark : ∀ p, halts p → marked (wire (f p)) ≠ 1) :
    ∃ p : RawInput, ¬ halts p ∧ marked (wire (f p)) ≠ 1 ∧
      ∃ N : Nonempty (Fin (Decoded (f p)).length), let _ := N
      entangledValue (NativeFinalListGame.game (Decoded (f p))) ≤ (9135 / 10000 : ℝ) := by
  have hcode (c : Code) : halts (Encodable.encode c, 0) ↔ (c.eval 0).Dom := by
    simp [halts, Denumerable.ofNat_encode]
  obtain ⟨c, hc, hm⟩ := exists_compiler_no_marked _ hw
    (fun c hc => hmark _ ((hcode c).mpr hc))
  let p : RawInput := (Encodable.encode c, 0)
  have hn : ¬ halts p := fun h => hc ((hcode c).mp h)
  obtain ⟨_, N, _, hno⟩ := hf.2 p
  exact ⟨p, hn, hm, N, hno hn⟩

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.diagonal_output
