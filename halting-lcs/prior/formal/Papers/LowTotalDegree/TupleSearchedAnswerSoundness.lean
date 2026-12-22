module

public import Papers.LowTotalDegree.TupleSearchedBinaryVerifier
public import Papers.LowTotalDegree.TupleAnswerReduction
import Mathlib.Tactic

/-! Same-state answer reduction directly for the binary coefficient verifier,
using the loss of the executable Boolean check rather than an external field
oracle. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling Matrix EndToEnd Cslib.Quantum
open scoped ComplexOrder

variable {s : ℕ} {width : Fin 5 → ℕ} {U X Y A B ι κ : Type}

local notation "L" => canonicalFiveLayout width s
local notation "h" => wireCount width s
local notation "E" => fieldExponent (wireCount width s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount width s) s
local notation "Pt" => (Fin (wireCount width s) → BinaryVerifierSymbol (wireCount width s) s)
local notation "D" => 4 * wireCount width s
local notation "Reply" => FiveAnswer Bits h D
local notation "Sym" => (AnswerIndex h → Bits)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Binary field wires are a vector of exactly the prescribed number of bits,
independently of which modulus the search finds. -/
def binaryVectorEquiv (n : ℕ) : Vector (ZMod 2) n ≃ (Fin n → ZMod 2) where
  toFun := Vector.get
  invFun := Vector.ofFn
  left_inv v := by
    apply Vector.ext
    intro i hi
    exact Vector.getElem_ofFn hi
  right_inv f := by
    funext i
    change (Vector.ofFn f)[i.val] = _
    exact Vector.getElem_ofFn i.isLt

def binarySymbolEquiv (n q : ℕ) : BinaryVerifierSymbol n q ≃ (Fin (fieldExponent n q) → ZMod 2) :=
  binaryVectorEquiv _

noncomputable instance binaryVectorFintype (n : ℕ) : Fintype (Vector (ZMod 2) n) :=
  Fintype.ofEquiv (Fin n → ZMod 2) (binaryVectorEquiv n).symm

theorem binarySymbol_natCard (n q : ℕ) :
    Nat.card (BinaryVerifierSymbol n q) = 2 ^ fieldExponent n q := by
  rw [Nat.card_congr (binarySymbolEquiv n q), Nat.card_eq_fintype_card]
  simp [ZMod.card]

variable [Fintype U] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Full loss of the executable verifier, with the canonically specified
uniform seed, point, raw direction, and tag. -/
noncomputable def searchedVerifierReject (ρ : Density)
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (M : FiveQuestion L U X Y Bits → POVM Reply ι) (N : U → Pt → POVM Sym κ) : ℝ :=
  letI := searchedExecutableBinaryField h s modulus hv
  (∑ t : Fin 8, avg univ (fun u => avg univ (fun z : Pt => avg univ (fun v : Pt =>
    MixedBlock.prob ρ (M (fiveAliceQuestion L L₁ L₂ u z v t)) (N u z)
      (fun a b => ¬searchedBinaryWireVerifier G u z v t a b = true))))) / 8

theorem searchedVerifierReject_eq (ρ : Density)
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (M : FiveQuestion L U X Y Bits → POVM Reply ι) (N : U → Pt → POVM Sym κ) :
    letI := searchedExecutableBinaryField h s modulus hv
    searchedVerifierReject ρ G L₁ L₂ modulus hv M N = fiveVerifierReject ρ L G L₁ L₂ M N := by
  simp only [searchedVerifierReject, fiveVerifierReject, fiveBranchReject]
  apply congrArg (fun r : ℝ => r / 8)
  refine sum_congr rfl fun t _ => ?_
  refine congrArg (avg (univ : Finset U)) (funext fun u => ?_)
  refine congrArg (avg (univ : Finset Pt)) (funext fun z => ?_)
  refine congrArg (avg (univ : Finset Pt)) (funext fun v => ?_)
  refine congrArg (MixedBlock.prob ρ _ _) (funext₂ fun a b => ?_)
  exact propext (not_congr (searchedBinaryWireVerifier_exact G u z v t a b modulus hv))

variable [Fintype A] [Fintype B] [Finite X] [Finite Y]

/-- Arbitrary finite-dimensional POVMs for the executable binary verifier
give a strategy for the original questions, on the exact original state. -/
theorem searched_answer_reduction_soundness
    (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (accept : U → A → B → Prop) (C : AnswerCircuit L G accept) (a₀ : A) (b₀ : B)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : FiveQuestion L U X Y Bits → POVM Reply ι) (N : U → Pt → POVM Sym κ) :
    ∃ M₀ : X → POVM A ι, ∃ N₀ : Y → POVM B κ,
      avg univ (fun u => MixedBlock.prob ρ (M₀ (L₁ u)) (N₀ (L₂ u))
          (fun a b => ¬accept u a b)) ≤
        answerReductionConstant * searchedVerifierReject ρ G L₁ L₂ modulus hv M N := by
  let _ := searchedExecutableBinaryField h s modulus hv
  have hh : 1 ≤ h := by unfold wireCount; omega
  have hcard : Fintype.card Bits = 2 ^ E :=
    Nat.card_eq_fintype_card.symm.trans (binarySymbol_natCard h s)
  have hq : 3200 * (D + 1) ≤ Fintype.card Bits := by
    rw [hcard]
    exact (le_max_left ..).trans (fieldTarget_le h s)
  have hroot : 2 * (3 * s + 3 + 5 * D) ≤ Fintype.card Bits := by
    rw [hcard]
    exact (le_max_right ..).trans (fieldTarget_le h s)
  rw [searchedVerifierReject_eq]
  exact five_verifier_soundness hh (by omega) (by omega) hroot (by omega) (R := 100)
    (by norm_num) (affine_line_classical_absolute hh hq) hρ hρ1 L
    (canonical_address_injective width s) G L₁ L₂ accept C a₀ b₀ M N

end Papers.LowTotalDegree.Tuple
