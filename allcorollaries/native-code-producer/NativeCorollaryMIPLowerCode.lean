import NativeCorollaryVerifierAnswers
import NativeMIPVerifierCode

/-! Install the executable short-answer code in the generic polynomial
one-round, fair-private-seed verifier model. No proof of the game value
is built into this verifier constructor. -/
set_option autoImplicit false
namespace HaltingLCS.NativeCorollaryVerifierCode
open Turing.MultiTapeTM ComputableInPolyTime
open NativeRowSyntax NativeRowEmitter NativeMIPVerifierCode

def makeVerifier (rows : List Bool → Table) (qBits : List Bool → ℕ)
    (hr : ComputableInPolyTime rows encBits tableEncoding)
    (hq : ComputableInPolyTime qBits encBits encUnary)
    (hAlice : ∀ x i, i < 2 ^ seedBits (rows x) → (questions (rows x,i)).1 < 2 ^ qBits x)
    (hBob : ∀ x i, i < 2 ^ seedBits (rows x) → (questions (rows x,i)).2 < 2 ^ qBits x) :
    Verifier where
  seedBits := seedBits ∘ rows
  questionBits := qBits
  answerBits := fun _ => 2
  alice := fun p => (questions (rows p.1,p.2)).1
  bob := fun p => (questions (rows p.1,p.2)).2
  accept := fun p => numericAccept ((rows p.1.1,p.1.2),p.2)
  seed_poly := seedBits_polytime.comp hr
  question_poly := hq
  answer_poly := const 2
  alice_poly := ((questions_polytime.comp (hr.comp (fst encBits encNat) |>.prod
    (snd encBits encNat))).fst')
  bob_poly := ((questions_polytime.comp (hr.comp (fst encBits encNat) |>.prod
    (snd encBits encNat))).snd')
  accept_poly := by
    have hs := fst encSeed (encPair encNat encNat)
    have hr' := hr.comp ((fst encBits encNat).comp hs)
    have hi := (snd encBits encNat).comp hs
    exact numericAccept_polytime.comp ((hr'.prod hi).prod (snd encSeed (encPair encNat encNat)))
  alice_lt := hAlice
  bob_lt := hBob

end HaltingLCS.NativeCorollaryVerifierCode

#print axioms HaltingLCS.NativeCorollaryVerifierCode.makeVerifier
