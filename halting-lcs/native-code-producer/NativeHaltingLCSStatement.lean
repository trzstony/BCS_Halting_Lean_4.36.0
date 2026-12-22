import NativeFinalListGame
import NativeRowEmitter
import NativeActualRootPackets

/-! The desired end-to-end theorem statement: the game is rebuilt from
the literal output alone, the time model charges all output occurrences,
and the two branches refer to the same compiler map. -/
set_option autoImplicit false
namespace HaltingLCS.NativeHaltingLCSSpecification

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open HaltingLCS.NativeActualRootPackets (RawInput encRaw)
open HaltingLCS.NativeFinalListGame (decode ValidEncodedRow)
open HaltingLCS.NativeRowSyntax (FinalWord)

noncomputable section

def halts (p : RawInput) : Prop := ((Denumerable.ofNat Nat.Partrec.Code p.1).eval p.2).Dom

def Decoded (x : List FinalWord) : List ExplicitCompiler.FinalRow := x.map decode

/-- Quantifies over a single deterministic bit-polynomial procedure on the
binary machine/input pair. The tag legality condition implies three
distinct literal names, checked after actual serialization. -/
def Correct (f : RawInput → List FinalWord) : Prop :=
    ComputableInPolyTime f encRaw (encList HaltingLCS.NativeRowEmitter.finalEncoding) ∧
    ∀ p,
      (∀ r ∈ f p, ValidEncodedRow r) ∧
      ∃ N : Nonempty (Fin (Decoded (f p)).length), let _ := N
      (halts p → ∃ d, 0 < d ∧ Nonempty (HaltingLCS.Positive.LiteralSolution (Decoded (f p)) d)) ∧
      (¬ halts p → entangledValue (NativeFinalListGame.game (Decoded (f p))) ≤ (9135/10000 : ℝ))

end
end HaltingLCS.NativeHaltingLCSSpecification
