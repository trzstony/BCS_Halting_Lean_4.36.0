import NativeCorollaryVerifierCode

/-! Numeric interface used for verifier tabulation: Alice's numbers 0–3
and Bob's 0–1 encode respectively two and one actual answer bits.
Larger padded codes always reject. -/
set_option autoImplicit false
namespace HaltingLCS.NativeCorollaryVerifierCode
open Turing.MultiTapeTM ComputableInPolyTime

abbrev NumericAnswers := ℕ × ℕ
abbrev NumericCheckInput := RandomInput × NumericAnswers
abbrev encNumericCheck : NumericCheckInput ↪ List Bool :=
  encPair encRandom (encPair encNat encNat)

def numericAccept (p : NumericCheckInput) : Bool :=
  if p.2.1 < 4 ∧ p.2.2 < 2 then
    accept (p.1, (p.2.1.testBit 0, p.2.1.testBit 1, p.2.2.testBit 0))
  else false

private theorem bitZero_polytime :
    ComputableInPolyTime (fun n : ℕ => n.testBit 0) encNat encBool := by
  simp only [Nat.testBit_zero]
  exact (binary_mod' id' (const 2)).decide_eq' (const 1)

private theorem bitOne_polytime :
    ComputableInPolyTime (fun n : ℕ => n.testBit 1) encNat encBool := by
  have h := bitZero_polytime.comp (binary_div' id' (const 2))
  convert h using 1
  funext n
  simp [Nat.testBit_eq_decide_div_mod_eq]

theorem numericAccept_polytime :
    ComputableInPolyTime numericAccept encNumericCheck encBool := by
  have hR := fst encRandom (encPair encNat encNat)
  have hN := snd encRandom (encPair encNat encNat)
  have hA := hN.fst'
  have hB := hN.snd'
  have h0 := bitZero_polytime.comp hA
  have h1 := bitOne_polytime.comp hA
  have hb := bitZero_polytime.comp hB
  have hc := accept_polytime.comp (hR.prod (h0.prod (h1.prod hb)))
  have hA₄ := binary_lt' hA (const 4)
  have hB₂ := binary_lt' hB (const 2)
  have h := hA₄.ite (hB₂.ite hc (const false)) (const false)
  change ComputableInPolyTime (fun p : NumericCheckInput => _) _ _
  simpa only [numericAccept, Function.comp_def, decide_eq_true_eq, ite_and] using h

end HaltingLCS.NativeCorollaryVerifierCode

#print axioms HaltingLCS.NativeCorollaryVerifierCode.numericAccept_polytime
