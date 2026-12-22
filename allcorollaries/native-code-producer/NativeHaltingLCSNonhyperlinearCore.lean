import NativeHaltingLCSVerified
import NativeHaltingLCSGroupModel
import NativeHaltingLCSComputability

set_option autoImplicit false

namespace HaltingLCS.NativeHaltingLCSSpecification

open Nat.Partrec (Code)
open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord)
open Papers.LowTotalDegree.BCSHalting NonhyperlinearWireGroup
open QuantumParallelRepetition (entangledValue)

/-- The compiled nonhalting instance with an exactly nontrivial central involution.
This does not yet assert commuting completeness or the metric-ultraproduct obstruction. -/
theorem compiled_mark_survives_gap :
    ∃ (f : RawInput → List FinalWord) (p : RawInput), Correct f ∧
      ¬ halts p ∧ marked (groupRows (f p)) ≠ 1 ∧
      ∃ N : Nonempty (Fin (Decoded (f p)).length), let _ := N
      entangledValue (NativeFinalListGame.game (Decoded (f p))) ≤ (9135 / 10000 : ℝ) := by
  obtain ⟨f,hf⟩ := theorem_1_1
  have hf' := compiler_computable hf
  have hwire := (groupRows_rec.to_comp.comp hf').comp
    (Computable.encode.pair (Computable.const (0 : ℕ)) :
      Computable (fun c : Code => (Encodable.encode c, 0)))
  have hmark (p : RawInput) (hp : halts p) : marked (groupRows (f p)) ≠ 1 := by
    obtain ⟨_, _, hyes, _⟩ := hf.2 p
    obtain ⟨d, hd, ⟨S⟩⟩ := hyes hp
    exact mark_survives_literal _ hd S
  obtain ⟨p, hn, hm, N, hgap⟩ := diagonal_output f hf groupRows hwire hmark
  exact ⟨f,p,hf,hn,hm,N,hgap⟩

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.compiled_mark_survives_gap
