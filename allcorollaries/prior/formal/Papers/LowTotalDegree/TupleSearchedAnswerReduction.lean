module

public import Papers.LowTotalDegree.TupleSearchedAnswerSoundness
public import Papers.LowTotalDegree.TuplePureRank
import Mathlib.Tactic

/-! Perfect completeness and least Schmidt rank for the same executable
answer-reduction verifier. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling Matrix EndToEnd StrategyMatrix Cslib.Quantum
open scoped ComplexOrder

variable {s : ℕ} {width : Fin 5 → ℕ} {U X Y A B ι : Type}
  [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]

local notation "L" => canonicalFiveLayout width s
local notation "h" => wireCount width s
local notation "E" => fieldExponent (wireCount width s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount width s) s
local notation "Pt" => (Fin (wireCount width s) → BinaryVerifierSymbol (wireCount width s) s)
local notation "D" => 4 * wireCount width s
local notation "Reply" => FiveAnswer Bits h D
local notation "Sym" => (AnswerIndex h → Bits)

/-- A perfect consistent and commuting projective strategy for the source
questions stays perfect on the original vector against the executable
binary checker. -/
theorem searched_answer_reduction_completeness
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (accept : U → A → B → Prop) (C : AnswerCircuit L G accept)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (widths_pos : ∀ i, 1 ≤ width i) (ψ : EuclideanSpace ℂ (ι × ι))
    (M₀ : X → POVM A ι) (N₀ : Y → POVM B ι)
    (hM₀ : ∀ x, IsProjPOVM (M₀ x)) (hN₀ : ∀ y, IsProjPOVM (N₀ y))
    (hC₁ : ∀ x a, CopyConsistent (coeff ψ) ((M₀ x).effect a))
    (hC₂ : ∀ y b, CopyConsistent (coeff ψ) ((N₀ y).effect b))
    (hComm : ∀ u a b, Commute ((M₀ (L₁ u)).effect a) ((N₀ (L₂ u)).effect b))
    (hPerfect : ∀ u a b, ¬accept u a b →
      ((M₀ (L₁ u)).kronecker (N₀ (L₂ u))).prob ψ (a, b) = 0) :
    letI := searchedExecutableBinaryField h s modulus hv
    ∃ (M : FiveQuestion L U X Y Bits → POVM Reply ι) (N : U → Pt → POVM Sym ι),
      (∀ q, IsProjPOVM (M q)) ∧ (∀ u z, IsProjPOVM (N u z)) ∧
      (∀ u z v t a b,
        let q := fiveAliceQuestion L L₁ L₂ u z v t
        CopyConsistent (coeff ψ) ((M q).effect a) ∧
        CopyConsistent (coeff ψ) ((N u z).effect b) ∧
        Commute ((M q).effect a) ((N u z).effect b)) ∧
      ∀ u z v t, pr ψ (M (fiveAliceQuestion L L₁ L₂ u z v t)) (N u z)
        (fun a b => ¬searchedBinaryWireVerifier G u z v t a b = true) = 0 := by
  let _ := searchedExecutableBinaryField h s modulus hv
  have hd : 3 * s + 1 + ∑ i, width i ≤ D := by
    unfold wireCount
    omega
  obtain ⟨M, N, hM, hN, hC, hPass⟩ :=
    five_verifier_perfect_completeness (F := Bits) (d := D) ψ L G L₁ L₂ M₀ N₀ hM₀ hN₀ hC₁ hC₂ hComm
      accept hPerfect C.encode₁ C.encode₂ C.extend widths_pos hd
  refine ⟨M, N, hM, hN, hC, fun u z v t => ?_⟩
  have he : (fun a b => ¬searchedBinaryWireVerifier G u z v t a b = true) =
      (fun a b => ¬fiveAccept L G u z v t a b) :=
    funext₂ fun a b => propext
      (not_congr (searchedBinaryWireVerifier_exact G u z v t a b modulus hv))
  rw [he]
  exact hPass u z v t

omit [Fintype ι] [DecidableEq ι] in
/-- Exact Schmidt-rank inequality for the actual executable verifier. -/
theorem searched_answer_reduction_rank [Fintype U] [Finite X] [Finite Y]
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (accept : U → A → B → Prop) (C : AnswerCircuit L G accept) (a₀ : A) (b₀ : B)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (δ : ℝ) (_hδ : answerReductionConstant * δ ≤ 1) :
    minSchmidtRank (fun _ _ ψ M N => avg univ (fun u =>
      pr ψ (M (L₁ u)) (N (L₂ u)) (fun a b => ¬accept u a b))) (1 - answerReductionConstant * δ) ≤
    minSchmidtRank (X := FiveQuestion L U X Y Bits) (Y := U × Pt) (A := Reply) (B := Sym)
      (fun _ _ ψ M N => searchedVerifierReject (pureStateDensity ψ)
        G L₁ L₂ modulus hv M (fun u z => N (u, z))) (1 - δ) := by
  have hC : 0 ≤ answerReductionConstant := by
    unfold answerReductionConstant BCSHalting.sharpBlockConstant
    positivity
  apply minSchmidtRank_transfer _ _ answerReductionConstant δ hC
  intro n m ψ M N hψ
  obtain ⟨M₀, N₀, hs⟩ := searched_answer_reduction_soundness G L₁ L₂ accept C a₀ b₀ modulus hv
    (pureStateDensity_pos ψ) (pureStateDensity_trace ψ hψ) M (fun u z => N (u, z))
  exact ⟨M₀, N₀, by simpa only [pureStateDensity_prob] using hs⟩

end Papers.LowTotalDegree.Tuple
