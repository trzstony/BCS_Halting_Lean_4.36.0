import NativeRevisionTighterRuntime
import NativeExplicitTableHalting

/-! The explicit-machine-table specialization of the tighter numeric
statement. Its polynomial bound is in the framed table/input bit length,
not a potentially inflated program-tree index. It is parameterized by
the exact compiler and its correctness, including the new quadratic one. -/
set_option maxHeartbeats 500000
namespace HaltingLCS.NativeRevisionTighterTables

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal ComputableInPolyTime
open NativeActualRootPackets (RawInput encRaw)
open NativeHaltingLCSSpecification (Decoded halts)
open NativeRowSyntax (FinalWord)
open NativeRevisionTighterRuntime
open NativeExplicitTableHalting NativeTableSerializationPrimrec
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition

noncomputable section

def CorrectTable9134 (f : (Desc × List Bool) → List FinalWord) : Prop :=
  ComputableInPolyTime f (encPair eDesc encBits) (encList NativeRowEmitter.finalEncoding) ∧
  ∀ p,
    (∀ row ∈ f p, NativeFinalListGame.ValidEncodedRow row) ∧
    ∃ N : Nonempty (Fin (Decoded (f p)).length), let _ := N
    ((p.1.eval (p.2.map Bool.toNat)).Dom →
      ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution (Decoded (f p)) d)) ∧
    (¬ (p.1.eval (p.2.map Bool.toNat)).Dom →
      entangledValue (NativeFinalListGame.game (Decoded (f p))) ≤ (9134/10000 : ℝ))

theorem table_of_correct (f : RawInput → List FinalWord) (h : Correct9134 f) :
    CorrectTable9134 (f ∘ rawTable) := by
  refine ⟨h.1.comp rawTable_polytime,?_⟩
  intro p
  obtain ⟨hv,N,hy,hn⟩ := h.2 (rawTable p)
  refine ⟨hv,N,?_,?_⟩
  · exact fun hp => hy ((rawTable_halts p).mpr hp)
  · exact fun hp => hn (fun hh => hp ((rawTable_halts p).mp hh))

end
end HaltingLCS.NativeRevisionTighterTables

#print axioms HaltingLCS.NativeRevisionTighterTables.table_of_correct
