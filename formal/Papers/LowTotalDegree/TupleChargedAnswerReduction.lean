module

public import Papers.LowTotalDegree.TupleChargedFieldSetup
public import Papers.LowTotalDegree.TupleSearchedVerifierCost
import Mathlib.Tactic

/-! Exact Boolean checking from a supplied circuit and sampled draw, including
field setup, with a polynomial bound in the explicit binary charge model. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

variable {m : Fin 5 → ℕ} {s : ℕ} {U : Type}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Pt" => Fin (wireCount m s) → BinaryVerifierSymbol (wireCount m s) s

/-- This independent executable Boolean checker computes the same modulus as
the native searched verifier, then performs precisely the charged core. -/
def chargedSearchedAnswerVerifier (G : U → CircuitCheck (Fin h) s)
    (u : U) (z v : Pt) (t : Fin 8) (a : FiveAnswer Bits h (4 * h)) (b : AnswerIndex h → Bits) :
    Bool × ℕ :=
  match hr : (chargedSearchModulus E).1 with
  | none => (false, (chargedSearchModulus E).2)
  | some modulus =>
    let hv := (chargedSearchModulus_exact E).symm.trans hr
    let r := searchedVerifierCoreCharged G modulus hv u z v t a b
    (r.1, (chargedSearchModulus E).2 + r.2)

theorem chargedSearchedAnswerVerifier_exact (G : U → CircuitCheck (Fin h) s)
    (u : U) (z v : Pt) (t : Fin 8) (a : FiveAnswer Bits h (4 * h)) (b : AnswerIndex h → Bits) :
    (chargedSearchedAnswerVerifier G u z v t a b).1 = searchedBinaryWireVerifier G u z v t a b := by
  unfold chargedSearchedAnswerVerifier
  split
  · rename_i hn
    rw [chargedSearchModulus_exact] at hn
    unfold searchedBinaryWireVerifier
    split
    · rfl
    · rename_i w hw
      rw [hn] at hw
      contradiction
  · exact searchedVerifierCoreCharged_exact G _ _ u z v t a b

/-- Fifth-degree polynomial bound in h, also allowing the stated polynomial
width and size parameters. No bound on source circuit generation is assumed. -/
theorem chargedSearchedAnswerVerifier_cost (G : U → CircuitCheck (Fin h) s)
    (u : U) (z v : Pt) (t : Fin 8) (a : FiveAnswer Bits h (4 * h)) (b : AnswerIndex h → Bits) :
    (chargedSearchedAnswerVerifier G u z v t a b).2 ≤
      (23 * 25600^5 + 3597 * 25600^3 + 6 * 25600 + 8) * (h + 1)^5 := by
  have hs : s ≤ h := by unfold wireCount; omega
  have hz : 23 * (25600 * (h + 1))^5 ≤
      (23 * 25600^5 + 3597 * 25600^3 + 6 * 25600 + 8) * (h + 1)^5 := by
    rw [mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold chargedSearchedAnswerVerifier
  split
  · exact (chosenSearchModulusCharge hs).trans hz
  · rename_i w hw
    apply (Nat.add_le_add (chosenSearchModulusCharge hs)
      (searchedVerifierCoreCharged_cost G w ((chargedSearchModulus_exact E).symm.trans hw)
        u z v t a b)).trans
    have h₁ : (3 * h + 6) * (h + 1) ≤ 6 * (h + 1)^5 := by
      calc
        _ ≤ (6 * (h + 1)) * (h + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 6 * (h + 1)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
    have h₂ : h ≤ (h + 1)^5 := by
      exact (Nat.le_succ h).trans (Nat.le_self_pow (by decide) _)
    calc
      _ = (23 * 25600^5 + 3597 * 25600^3) * (h + 1)^5 +
          25600 * ((3 * h + 6) * (h + 1)) + 8 * s := by ring
      _ ≤ (23 * 25600^5 + 3597 * 25600^3) * (h + 1)^5 +
          25600 * (6 * (h + 1)^5) + 8 * (h + 1)^5 :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₁) _)
          (Nat.mul_le_mul_left _ (hs.trans h₂))
      _ = _ := by ring

end Papers.LowTotalDegree.Tuple
