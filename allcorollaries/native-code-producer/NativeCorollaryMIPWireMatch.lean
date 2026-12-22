import NativeCorollaryMIPWireWeightBridge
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

variable (rowBound : (rowsOf rs).size ≤ questionCount V w)
variable (varBound : B ≤ questionCount V w)

def matchOfWire :
    NativeMIPRepeatedCodec.Match V w (short rs B fit sorted) where
  ex := Fin.castLEEmb rowBound
  ey := Fin.castLEEmb varBound
  ea := aliceEquiv.toEmbedding.trans (finCongr (answer_count_eq V w hans).symm).toEmbedding
  eb := bobEquiv.toEmbedding.trans
    (Fin.castLEEmb (show 2 ≤ answerCount V w by rw [answer_count_eq V w hans]; decide))
  getX i := (chosen V w rs hseed B fit sorted i).1
  getY i := (chosen V w rs hseed B fit sorted i).2
  alice_exact i := congrArg Prod.fst (branch_questions V w rs hseed hquestions B fit sorted i)
  bob_exact i := congrArg Prod.snd (branch_questions V w rs hseed hquestions B fit sorted i)
  weight_exact x y := weight_on_wire_bridge V w rs hseed B fit sorted x y
  accept_exact i a b := by
    let aa := aliceEquiv a
    let bb := bobEquiv b
    have h := accept_on_wire V w rs hseed haccept B fit sorted i aa bb
    change V.accept ((w,i.val),aa.val,bb.val) = _
    have ha : decodeAlice aa = a := decodeAlice_encodeAlice a
    have hb : decodeBob bb = b := decodeBob_encodeBob b
    rwa [ha,hb] at h
  accept_padding i a b h := by
    have hb : b.val < 2 := by
      rw [haccept] at h
      unfold numericAccept at h
      split at h
      · rename_i h'
        exact h'.2
      · exact Bool.noConfusion h
    let aa : Fin 4 := Fin.cast (answer_count_eq V w hans) a
    let bb : Fin 2 := ⟨b.val,hb⟩
    refine ⟨⟨decodeAlice aa,?_⟩,⟨decodeBob bb,?_⟩⟩
    · apply Fin.ext
      change (encodeAlice (decodeAlice aa)).val = a.val
      rw [encodeAlice_decodeAlice]
      rfl
    · apply Fin.ext
      change (encodeBob (decodeBob bb)).val = b.val
      rw [encodeBob_decodeBob]


end
end HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch

#print axioms HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch.matchOfWire
