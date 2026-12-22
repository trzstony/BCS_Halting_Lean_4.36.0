import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Effective one-round two-player verifier interface. Each input has a
polynomially bounded number of private fair bits. The two question routines
and the decision routine are polynomial time. The latter still sees the
private seed, which is not included in either question. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace HaltingLCS.NativeMIPVerifierCode
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Input := List Bool
abbrev SeedInput := Input × ℕ
abbrev Answers := ℕ × ℕ
def encSeed : SeedInput ↪ List Bool := encPair encBits encNat
def encAccept : (SeedInput × Answers) ↪ List Bool := encPair encSeed (encPair encNat encNat)

structure Verifier where
  seedBits : Input → ℕ
  questionBits : Input → ℕ
  answerBits : Input → ℕ
  alice : SeedInput → ℕ
  bob : SeedInput → ℕ
  accept : SeedInput × Answers → Bool
  seed_poly : ComputableInPolyTime seedBits encBits encUnary
  question_poly : ComputableInPolyTime questionBits encBits encUnary
  answer_poly : ComputableInPolyTime answerBits encBits encUnary
  alice_poly : ComputableInPolyTime alice encSeed encNat
  bob_poly : ComputableInPolyTime bob encSeed encNat
  accept_poly : ComputableInPolyTime accept encAccept encBool
  alice_lt : ∀ x i, i < 2 ^ seedBits x → alice (x,i) < 2 ^ questionBits x
  bob_lt : ∀ x i, i < 2 ^ seedBits x → bob (x,i) < 2 ^ questionBits x

end HaltingLCS.NativeMIPVerifierCode
