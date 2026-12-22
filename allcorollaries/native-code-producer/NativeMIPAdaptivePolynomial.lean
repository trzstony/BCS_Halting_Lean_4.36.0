import NativeMIPAdaptiveSyntax
import NativeOrderedEmitter

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeAdaptiveTranscript
open Turing.MultiTapeTM ComputableInPolyTime

abbrev encPrefix : Prefix ↪ List Bool :=
  encPair encBits (encPair encNat (encList encNat))
abbrev encQuery : Query ↪ List Bool := encPair encNat encNat

/-- Classical adaptive interaction with finitely many polynomially bounded
turns and bits, a bit-polynomial visible-query routine and final predicate.
The upper bound is proved even for the larger total computable model. -/
structure PolynomialVerifier (V : Verifier) : Prop where
  provers : ComputableInPolyTime V.provers encBits encUnary
  seedBits : ComputableInPolyTime V.seedBits encBits encUnary
  rounds : ComputableInPolyTime V.rounds encBits encUnary
  answerBits : ComputableInPolyTime V.answerBits encBits encUnary
  query : ComputableInPolyTime V.query encPrefix encQuery
  accept : ComputableInPolyTime V.accept encPrefix encBool

theorem oneSeed_poly : ComputableInPolyTime oneSeed encPrefix NativeMIPVerifierCode.encSeed := by
  have h : ComputableInPolyTime (id : Prefix → Prefix) encPrefix encPrefix := id'
  exact h.fst'.prod h.snd'.fst'

theorem oneQuery_poly (V : OneRound) : ComputableInPolyTime (oneQuery V) encPrefix encQuery := by
  have h : ComputableInPolyTime (id : Prefix → Prefix) encPrefix encPrefix := id'
  have h0 : ComputableInPolyTime (fun _ : Prefix => (0 : ℕ)) encPrefix encNat := const 0
  have h1 : ComputableInPolyTime (fun _ : Prefix => (1 : ℕ)) encPrefix encNat := const 1
  let hn := (length_list encNat).comp h.snd'.snd'
  have ht := hn.decide_eq' (const 0)
  have ha := h0.prod (V.alice_poly.comp oneSeed_poly)
  have hb := h1.prod (V.bob_poly.comp oneSeed_poly)
  apply (ht.ite ha hb).of_enc_eq
  intro p
  cases hlist : p.2.2 <;> simp [oneQuery,hlist]

theorem oneAccept_poly (V : OneRound) : ComputableInPolyTime (oneAccept V) encPrefix encBool := by
  have h : ComputableInPolyTime (id : Prefix → Prefix) encPrefix encPrefix := id'
  have h0 : ComputableInPolyTime (fun _ : Prefix => (0 : ℕ)) encPrefix encUnary := const 0
  have h1 : ComputableInPolyTime (fun _ : Prefix => (1 : ℕ)) encPrefix encUnary := const 1
  have ha := listGetDWithInput h.snd'.snd' h0 0
  have hb := listGetDWithInput h.snd'.snd' h1 0
  exact V.accept_poly.comp (oneSeed_poly.prod (ha.prod hb))

theorem ofOneRound_polynomial (V : OneRound) : PolynomialVerifier (ofOneRound V) :=
  ⟨const 2,V.seed_poly,const 2,V.answer_poly,oneQuery_poly V,oneAccept_poly V⟩

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.ofOneRound_polynomial
