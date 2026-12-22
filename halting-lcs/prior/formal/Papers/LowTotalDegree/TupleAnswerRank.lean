module

public import Papers.LowTotalDegree.TupleAnswerReduction
public import Papers.LowTotalDegree.TuplePureRank
import Mathlib.Tactic

/-! The manuscript's least-Schmidt-rank consequence for the same verifier. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix EndToEnd StrategyMatrix DiagonalSampling Cslib.Quantum
open scoped ComplexOrder

variable {U X Y A B : Type} [Fintype U] [Finite X] [Finite Y] [Fintype A] [Fintype B]
  {width : Fin 5 → ℕ} {s : ℕ}

local notation "Lw" => canonicalFiveLayout width s
local notation "hw" => wireCount width s
local notation "Fw" => verifierField (wireCount width s) s
local notation "dw" => 4 * wireCount width s
local notation "Pw" => (Fin (wireCount width s) → verifierField (wireCount width s) s)
local notation "Bw" => (AnswerIndex (wireCount width s) → verifierField (wireCount width s) s)
local notation "Aw" => FiveAnswer (verifierField (wireCount width s) s) (wireCount width s)
  (4 * wireCount width s)

/-- The two actual games satisfy the claimed inequality for least Schmidt rank,
with infinity for an unattained threshold. -/
theorem answer_reduction_rank [Fintype Fw] [DecidableEq Fw]
    (G : U → CircuitCheck (Fin hw) s) (L₁ : U → X) (L₂ : U → Y)
    (accept : U → A → B → Prop) (C : AnswerCircuit Lw G accept) (a₀ : A) (b₀ : B)
    (δ : ℝ) (_hδ : answerReductionConstant * δ ≤ 1) :
    minSchmidtRank (fun _ _ ψ M N => avg univ (fun u =>
      pr ψ (M (L₁ u)) (N (L₂ u)) (fun a b => ¬accept u a b))) (1 - answerReductionConstant * δ) ≤
    minSchmidtRank (X := FiveQuestion Lw U X Y Fw) (Y := U × Pw) (A := Aw) (B := Bw)
      (fun _ _ ψ M N => fiveVerifierReject (d := dw) (pureStateDensity ψ) Lw G L₁ L₂ M
        (fun u (z : Pw) => N (u, z))) (1 - δ) := by
  have hC : 0 ≤ answerReductionConstant := by
    unfold answerReductionConstant BCSHalting.sharpBlockConstant
    positivity
  apply minSchmidtRank_transfer _ _ answerReductionConstant δ hC
  intro n m ψ M N hψ
  obtain ⟨M₀, N₀, hs⟩ := answer_reduction_soundness G L₁ L₂ accept C a₀ b₀
    (pureStateDensity_pos ψ) (pureStateDensity_trace ψ hψ) M (fun u z => N (u, z))
  exact ⟨M₀, N₀, by simpa only [pureStateDensity_prob] using hs⟩

end Papers.LowTotalDegree.Tuple
