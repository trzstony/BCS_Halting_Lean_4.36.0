module

public import Papers.LowTotalDegree.TupleNativeAnswerSoundness
import Mathlib.Tactic

/-! The exact least-Schmidt-rank comparison for strategies on the actual
native visible packet alphabets. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open ConditionalProgram Finset Matrix EndToEnd StrategyMatrix DiagonalSampling Cslib.Quantum
open scoped ComplexOrder

variable {m : Fin 5 → ℕ} {s k : ℕ} {A B X Y : Type}
  [Fintype A] [Fintype B] [Finite X] [Finite Y]

local notation "L" => canonicalFiveLayout m s
local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "U" => BinaryWord (Fin k)
local notation "Reply" => FiveAnswer Bits h (4 * h)
local notation "Values" => (AnswerIndex h → Bits)

set_option maxHeartbeats 800000 in
-- This instantiates the same-state theorem at a dependent pure-state density.
theorem native_answer_reduction_rank (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Qs : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (accept : U → A → B → Prop) (C : AnswerCircuit L (fun u => (W.circuit u).1) accept)
    (a₀ : A) (b₀ : B)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (δ : ℝ) (_hδ : answerReductionConstant * δ ≤ 1) :
    minSchmidtRank (fun _ _ ψ M N => avg univ (fun u =>
      pr ψ (M (W.left u).1) (N (W.right u).1) (fun a b => ¬accept u a b)))
      (1 - answerReductionConstant * δ) ≤
    minSchmidtRank (X := List Bool) (Y := List Bool) (A := Reply) (B := Values)
      (fun _ _ ψ M N => nativeAnswerRejection (pureStateDensity ψ) W el er Qs P M N) (1 - δ) := by
  have hC : 0 ≤ answerReductionConstant := by
    unfold answerReductionConstant BCSHalting.sharpBlockConstant
    positivity
  apply minSchmidtRank_transfer _ _ answerReductionConstant δ hC
  intro n m ψ M N hψ
  obtain ⟨M₀, N₀, hs⟩ := native_answer_reduction_soundness W el er Qs P
    accept C a₀ b₀ modulus hm (pureStateDensity_pos ψ) (pureStateDensity_trace ψ hψ) M N
  exact ⟨M₀, N₀, by simpa only [pureStateDensity_prob] using hs⟩

end Papers.LowTotalDegree.Tuple
