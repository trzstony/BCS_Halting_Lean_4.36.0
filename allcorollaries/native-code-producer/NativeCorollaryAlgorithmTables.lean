import NativeCorollaryAlgorithm
import NativeExplicitTableHalting
import NativeOrderedEmitter

set_option autoImplicit false
set_option maxHeartbeats 300000
namespace HaltingLCS.NativeHaltingLCSSpecification

open Turing.MultiTapeTM
open Turing.MultiTapeTM.Universal (Desc)
open ComputableInPolyTime
open NativeActualRootPackets (RawInput encRaw)
open NativeRowSyntax NativeRowEmitter NativeOrderedEmitter
open NativeExplicitTableHalting (rawTable rawTable_halts rawTable_polytime)
open NativeTableSerializationPrimrec (eDesc)
open Packed

/-- Export the same unrepeated compiler on explicit machine tables, with
the canonical within-row sorting included in the executable output. -/
theorem cor_algorithm_explicit_tables :
    ∃ f : Desc × List Bool → Table,
      ComputableInPolyTime f (encPair eDesc encBits) tableEncoding ∧
      ∃ gap : ℝ, 0 < gap ∧ ∀ p,
        BasePromise (baseArray (f p)) gap ((p.1.eval (p.2.map Bool.toNat)).Dom) := by
  obtain ⟨f,hf,gap,hgap,hcor⟩ := cor_algorithm
  refine ⟨sortTable ∘ f ∘ rawTable, (sortTable_polytime.comp hf).comp rawTable_polytime,
    gap,hgap,fun p => ?_⟩
  simpa only [Function.comp_apply,baseArray_sortTable,rawTable_halts] using hcor (rawTable p)

end HaltingLCS.NativeHaltingLCSSpecification
#print axioms HaltingLCS.NativeHaltingLCSSpecification.cor_algorithm_explicit_tables
