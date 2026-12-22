import NativeCorollaryVerifierExact
import NativeCorollaryVerifierAnswers

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace HaltingLCS.NativeCorollaryVerifierCode

def decodeAlice (a : Fin 4) : Fin 2 → ZMod 2 :=
  toAlice (a.val.testBit 0) (a.val.testBit 1)

def decodeBob (b : Fin 2) : Fin 1 → ZMod 2 :=
  toBob (b.val.testBit 0)

def encodeAlice (a : Fin 2 → ZMod 2) : Fin 4 :=
  ⟨(a 0).val + 2*(a 1).val, by
    have h0 := (a 0).val_lt
    have h1 := (a 1).val_lt
    omega⟩

def encodeBob (b : Fin 1 → ZMod 2) : Fin 2 := ⟨(b 0).val,(b 0).val_lt⟩

theorem encodeAlice_decodeAlice (a : Fin 4) : encodeAlice (decodeAlice a) = a := by
  fin_cases a <;> decide

theorem encodeBob_decodeBob (b : Fin 2) : encodeBob (decodeBob b) = b := by
  fin_cases b <;> decide

theorem decodeAlice_encodeAlice (a : Fin 2 → ZMod 2) : decodeAlice (encodeAlice a) = a := by
  funext i
  have h0 : a 0 = 0 ∨ a 0 = 1 := Papers.LowTotalDegree.BCSHalting.BaseAffineData.zmod_cases _
  have h1 : a 1 = 0 ∨ a 1 = 1 := Papers.LowTotalDegree.BCSHalting.BaseAffineData.zmod_cases _
  fin_cases i <;> rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;>
    simp [decodeAlice,encodeAlice,toAlice,h0,h1,Papers.LowTotalDegree.BCSHalting.BaseAffineData.ofBool] <;>
    decide

theorem decodeBob_encodeBob (b : Fin 1 → ZMod 2) : decodeBob (encodeBob b) = b := by
  funext i
  have h : b 0 = 0 ∨ b 0 = 1 := Papers.LowTotalDegree.BCSHalting.BaseAffineData.zmod_cases _
  fin_cases i <;> rcases h with h|h <;>
    simp [decodeBob,encodeBob,toBob,h,Papers.LowTotalDegree.BCSHalting.BaseAffineData.ofBool] <;>
    decide

def aliceEquiv : (Fin 2 → ZMod 2) ≃ Fin 4 :=
  ⟨encodeAlice,decodeAlice,decodeAlice_encodeAlice,encodeAlice_decodeAlice⟩

def bobEquiv : (Fin 1 → ZMod 2) ≃ Fin 2 :=
  ⟨encodeBob,decodeBob,decodeBob_encodeBob,encodeBob_decodeBob⟩

end HaltingLCS.NativeCorollaryVerifierCode

#print axioms HaltingLCS.NativeCorollaryVerifierCode.decodeAlice_encodeAlice
#print axioms HaltingLCS.NativeCorollaryVerifierCode.decodeBob_encodeBob
