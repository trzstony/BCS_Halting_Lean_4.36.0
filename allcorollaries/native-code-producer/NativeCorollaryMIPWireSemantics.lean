import NativeMIPVerifierTable
import NativeCorollaryVerifierExact
import NativeCorollaryAnswerEquiv
import NativeMIPBaseMatch




set_option autoImplicit false
set_option maxHeartbeats 280000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeRowSyntax NativeRowEmitter
open NativeCorollaryVerifierCode NativeMIPVerifierCode NativeMIPFairGame

open NativeCorollarySampler ConcreteBaseLayout
open scoped BigOperators

noncomputable section
variable (V : Verifier) (w : Input) (rs : Table)
variable (hseed : V.seedBits w = seedBits rs)
variable (hans : V.answerBits w = 2)
variable (hquestions : ∀ j : ℕ, (V.alice (w,j), V.bob (w,j)) = questions (rs,j))
variable (haccept : ∀ j a b : ℕ, V.accept ((w,j),a,b) = numericAccept ((rs,j),a,b))
variable (B : ℕ) (fit : Fits (rowsOf rs) B)
variable (sorted : Sorted (rowsOf rs))
variable [Nonempty (Fin (rowsOf rs).size)]

abbrev short := fairGame (layoutOf rs B fit sorted)
  (widthOf rs B fit sorted) (enumerator rs)

include hseed in
theorem seeds_eq : seedCount V w =
    2 ^ Nat.clog 2 (NativeCorollarySampler.count (X := Fin (rowsOf rs).size)) := by
  rw [seedCount,hseed,seedBits,count_exact]

abbrev seed (i : Fin (seedCount V w)) :
    NativeCorollarySampler.seeds (X := Fin (rowsOf rs).size) :=
  Fin.cast (seeds_eq V w rs hseed) i

abbrev chosen (i : Fin (seedCount V w)) :=
  sampledPair rs B fit sorted (seed V w rs hseed i)

include hquestions in
theorem branch_questions (i : Fin (seedCount V w)) :
    ((branch V (w,i.val)).1,(branch V (w,i.val)).2.1) =
    ((chosen V w rs hseed B fit sorted i).1.val,(chosen V w rs hseed B fit sorted i).2.val) :=
  (hquestions i.val).trans (questions_exact rs B fit sorted (seed V w rs hseed i))

include hans in
theorem answer_count_eq : answerCount V w = 4 := by rw [answerCount,hans]; decide

include haccept in
theorem accept_on_wire (i : Fin (seedCount V w)) (a : Fin 4) (b : Fin 2) :
    V.accept ((w,i.val),a.val,b.val) =
      (short rs B fit sorted).predicate
        (chosen V w rs hseed B fit sorted i).1
        (chosen V w rs hseed B fit sorted i).2 (decodeAlice a) (decodeBob b) := by
  have h : numericAccept ((rs,i.val),a.val,b.val) =
      accept ((rs,i.val),a.val.testBit 0,a.val.testBit 1,b.val.testBit 0) := by
    unfold numericAccept
    rw [ite_eq_left (show a.val < 4 ∧ b.val < 2 from ⟨a.isLt,b.isLt⟩)]
  exact (haccept i.val a.val b.val).trans (h.trans
    (accept_exact rs B fit sorted (seed V w rs hseed i)
      (a.val.testBit 0) (a.val.testBit 1) (b.val.testBit 0)))

end
end HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch

#print axioms HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch.branch_questions
#print axioms HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch.accept_on_wire
