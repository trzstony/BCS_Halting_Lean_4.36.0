module

public import Papers.LowTotalDegree.TupleChargedVerifier
import Mathlib.Tactic

/-! After field setup, the actual five-branch Boolean verifier has a checked
polynomial bound in the explicit coefficient-charge model of this directory.
The supplied circuit and sampled questions are inputs to this core. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Polynomial

theorem searchedFieldExpr_exact (n s : ℕ)
    (modulus : Vector (ZMod 2) (fieldExponent n s + 1))
    (hv : searchBinaryModulus (fieldExponent n s) = some modulus)
    (x : FieldCheckExpr (BinaryVerifierSymbol n s)) :
    letI := searchedExecutableBinaryField n s modulus hv
    (chargedFieldExpr modulus x).1 = x.eval := by
  let _ := searchedExecutableBinaryField n s modulus hv
  have he := fieldExponent_pos n s
  obtain ⟨hm, hi, hd⟩ := searchBinaryModulus_sound he hv
  let _ : Fact (Irreducible (polynomialFromWire modulus.get)) := ⟨hi⟩
  have hOne := hm.coeff_natDegree
  rw [hd, polynomialFromWire_coeff, wireCoeff, dite_eq_left (Nat.lt_succ_self _)] at hOne
  exact chargedFieldExpr_exact modulus he hOne hm
    ((degree_eq_natDegree hm.ne_zero).trans (congrArg (Nat.cast : ℕ → WithBot ℕ) hd)) x

variable {m : Fin 5 → ℕ} {s : ℕ} {U : Type}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Pt" => Fin (wireCount m s) → BinaryVerifierSymbol (wireCount m s) s

/-- The same check on an already-found modulus. Its cost counts the actual
arithmetic and bit comparisons of the instrumented core, excluding setup. -/
def searchedVerifierCoreCharged (G : U → CircuitCheck (Fin h) s)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (u : U) (z v : Pt) (t : Fin 8) (a : FiveAnswer Bits h (4 * h)) (b : AnswerIndex h → Bits) :
    Bool × ℕ :=
  letI := searchedExecutableBinaryField h s modulus hv
  chargedFiveCore (chargedFieldExpr modulus) E (canonicalFiveLayout m s) (G u) z v t a b

theorem searchedVerifierCoreCharged_exact (G : U → CircuitCheck (Fin h) s)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (u : U) (z v : Pt) (t : Fin 8) (a : FiveAnswer Bits h (4 * h)) (b : AnswerIndex h → Bits) :
    (searchedVerifierCoreCharged G modulus hv u z v t a b).1 =
      searchedBinaryWireVerifier G u z v t a b := by
  let _ := searchedExecutableBinaryField h s modulus hv
  apply Bool.eq_iff_iff.mpr
  rw [searchedBinaryWireVerifier_exact G u z v t a b modulus hv]
  unfold searchedVerifierCoreCharged
  rw [chargedFiveCore_exact _ _ (searchedFieldExpr_exact h s modulus hv)]
  exact fiveWireVerifier_exact _ _ _ _ _ _ _ _

theorem searchedVerifierCoreCharged_cost (G : U → CircuitCheck (Fin h) s)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (u : U) (z v : Pt) (t : Fin 8) (a : FiveAnswer Bits h (4 * h)) (b : AnswerIndex h → Bits) :
    (searchedVerifierCoreCharged G modulus hv u z v t a b).2 ≤
      109 * (h + 1)^2 * (33 * (25600 * (h + 1))^3) +
        (3 * h + 6) * (25600 * (h + 1)) + 8 * s := by
  let _ := searchedExecutableBinaryField h s modulus hv
  have hs : s ≤ h := by unfold wireCount; omega
  have hE : E ≤ 25600 * (h + 1) :=
    (Nat.lt_two_pow_self (n := E)).le.trans (fieldPower_linear hs).le
  calc
    _ ≤ verifierFieldOps h s * binaryFieldOpCharge E + (3 * h + 6) * E + 8 * s :=
      chargedFiveCore_cost _ _ (chargedFieldExpr_cost modulus) _ _ _ _ _ _ _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul (verifierFieldOps_quadratic hs) (chosenFieldOpCharge_cubic hs))
      (Nat.mul_le_mul_left _ hE)) _

end Papers.LowTotalDegree.Tuple
