import NativeStandaloneCodeEmitter

/-! Resource bounds of the arbitrary-coordinate compiler are measured in
the length of the framed bit input, including all rational weight digits. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option maxRecDepth 3500
namespace HaltingLCS.NativeStandaloneCodeResources

open Turing.MultiTapeTM ComputableInPolyTime
open NativeRootKernelChecks (Input encInput)
open NativeStandaloneCodeEmitter (compile encOutput compile_polytime)
attribute [local irreducible] compile

theorem bit_length_polynomial :
    ∃ P : Polynomial ℕ, ∀ x : Input, (encOutput (compile x)).length ≤ P.eval ((encInput x).length) := by
  obtain ⟨c,d,hP⟩ := compile_polytime.polyBounded_length.exists_le
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun x => ?_⟩
  simpa using hP x

theorem relator_count_polynomial :
    ∃ P : Polynomial ℕ, ∀ x : Input, (compile x).2.2.length ≤ P.eval ((encInput x).length) := by
  obtain ⟨P,h⟩ := bit_length_polynomial
  refine ⟨P, fun x => (length_le_length_encList NativeCodeExtras.encWordTicket _).trans ?_⟩
  have hb : (encList NativeCodeExtras.encWordTicket (compile x).2.2).length ≤
      (encOutput (compile x)).length := by
    simp only [encOutput,length_encPair]
    omega
  exact hb.trans (h x)

theorem original_name_count_polynomial :
    ∃ P : Polynomial ℕ, ∀ x : Input, (compile x).1.2.length ≤ P.eval ((encInput x).length) := by
  obtain ⟨P,h⟩ := bit_length_polynomial
  refine ⟨P, fun x => (length_le_length_encList encBits _).trans ?_⟩
  have hb : (encList encBits (compile x).1.2).length ≤ (encOutput (compile x)).length := by
    simp only [encOutput,NativeCodeExtras.encInput,length_encPair]
    omega
  exact hb.trans (h x)

end HaltingLCS.NativeStandaloneCodeResources

#print axioms HaltingLCS.NativeStandaloneCodeResources.bit_length_polynomial
#print axioms HaltingLCS.NativeStandaloneCodeResources.relator_count_polynomial
#print axioms HaltingLCS.NativeStandaloneCodeResources.original_name_count_polynomial
