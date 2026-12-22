import NativeCorollaryUnamplifiedPacked

/-! Halting-LCS manuscript cor:algorithm on the explicit binary
program-index/input wire, prior to the repetition/comparison stage. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace HaltingLCS.NativeHaltingLCSSpecification

open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets NativeRowSyntax NativeRowEmitter SortedBaseRows
open Packed

theorem cor_algorithm :
    ∃ f : RawInput → Table,
      ComputableInPolyTime f encRaw tableEncoding ∧
      ∃ gap : ℝ, 0 < gap ∧ ∀ p,
        BasePromise (sortAll (baseArray (f p))) gap (halts p) := by
  let eq := Fintype.equivFin BinaryPairedPrefix.States
  let es := Fintype.equivFin BinaryUniversalPrefix.Tape
  exact ⟨unamplifiedCompiler eq es,unamplifiedCompiler_polytime eq es,
    unamplifiedCompiler_correct eq es⟩

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.cor_algorithm
