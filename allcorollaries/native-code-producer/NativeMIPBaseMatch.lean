import NativeMIPVerifierTable
import Papers.LowTotalDegree.BCSHalting.UpstreamGame

set_option autoImplicit false
namespace HaltingLCS.NativeMIPRepeatedCodec
open NativeMIPVerifierCode NativeMIPFairGame
open QuantumParallelRepetition
open scoped BigOperators
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

structure Match (V : Verifier) (w : Input) (G : Game X Y A B) where
  ex : X ↪ Fin (questionCount V w)
  ey : Y ↪ Fin (questionCount V w)
  ea : A ↪ Fin (answerCount V w)
  eb : B ↪ Fin (answerCount V w)
  getX : Fin (seedCount V w) → X
  getY : Fin (seedCount V w) → Y
  alice_exact : ∀ i, V.alice (w,i.val) = (ex (getX i)).val
  bob_exact : ∀ i, V.bob (w,i.val) = (ey (getY i)).val
  weight_exact : ∀ x y, G.questionWeight x y =
    (∑ i : Fin (seedCount V w), if getX i = x ∧ getY i = y then (1 : ℝ) else 0) /
      seedCount V w
  accept_exact : ∀ i a b,
    V.accept ((w,i.val),(ea a).val,(eb b).val) = G.predicate (getX i) (getY i) a b
  accept_padding : ∀ (i : Fin (seedCount V w)) (a b : Fin (answerCount V w)),
    V.accept ((w,i.val),a.val,b.val) = true → a ∈ Set.range ea ∧ b ∈ Set.range eb

end HaltingLCS.NativeMIPRepeatedCodec
