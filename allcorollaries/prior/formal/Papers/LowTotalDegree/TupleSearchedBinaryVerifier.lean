module

public import Papers.LowTotalDegree.TupleBinaryExecutableField
public import Papers.LowTotalDegree.TupleExecutableVerifier
import Mathlib.Tactic

/-! End-to-end executable check on binary coefficient wires: compute the
monic irreducible field modulus, then run exactly the canonical typed check
with the checked residue operations. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Polynomial

abbrev BinaryVerifierSymbol (h s : ℕ) := Vector (ZMod 2) (fieldExponent h s)

/-- Run the actual found modulus as an executable field, rather than reading
a noncomputable choice of an arithmetic operation table. -/
@[instance_reducible] def searchedExecutableBinaryField (h s : ℕ)
    (v : Vector (ZMod 2) (fieldExponent h s + 1))
    (hv : searchBinaryModulus (fieldExponent h s) = some v) : Field (BinaryVerifierSymbol h s) := by
  have hE := fieldExponent_pos h s
  obtain ⟨hm, hi, hd⟩ := searchBinaryModulus_sound hE hv
  letI : Fact (Irreducible (polynomialFromWire v.get)) := ⟨hi⟩
  have hOne := hm.coeff_natDegree
  rw [hd, polynomialFromWire_coeff, wireCoeff, dite_eq_left (Nat.lt_succ_self _)] at hOne
  exact executableBinaryField v hE hOne hm
    ((degree_eq_natDegree hm.ne_zero).trans (congrArg (Nat.cast : ℕ → WithBot ℕ) hd))

variable {s : ℕ} {m : Fin 5 → ℕ} {U : Type}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "D" => 4 * wireCount m s

/-- Check a draw on its concrete binary field symbols. The no-modulus branch
is syntactically necessary but is unreachable at the chosen exponent. -/
def searchedBinaryWireVerifier (G : U → CircuitCheck (Fin h) s)
    (u : U) (z v : Fin h → Bits) (t : Fin 8)
    (a : FiveAnswer Bits h D) (b : AnswerIndex h → Bits) : Bool :=
  match hv : searchBinaryModulus E with
  | none => false
  | some modulus =>
    letI := searchedExecutableBinaryField h s modulus hv
    fiveWireVerifier (canonicalFiveLayout m s) G u z v t a b

theorem searchedBinaryWireVerifier_exact (G : U → CircuitCheck (Fin h) s)
    (u : U) (z v : Fin h → Bits) (t : Fin 8)
    (a : FiveAnswer Bits h D) (b : AnswerIndex h → Bits)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus) :
    letI := searchedExecutableBinaryField h s modulus hv
    searchedBinaryWireVerifier G u z v t a b = true ↔
      fiveAccept (canonicalFiveLayout m s) G u z v t a b := by
  let _ := searchedExecutableBinaryField h s modulus hv
  unfold searchedBinaryWireVerifier
  split
  · rename_i hn
    rw [hv] at hn
    contradiction
  · rename_i w hw
    have he : w = modulus := Option.some.inj (hw.symm.trans hv)
    subst w
    exact fiveWireVerifier_exact (canonicalFiveLayout m s) G u z v t a b

end Papers.LowTotalDegree.Tuple
