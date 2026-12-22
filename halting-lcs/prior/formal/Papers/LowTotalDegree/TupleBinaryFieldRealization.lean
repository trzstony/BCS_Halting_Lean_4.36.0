module

public import Papers.LowTotalDegree.TupleBinaryModulusSearch
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-! The modulus computed by the binary search presents the very field used in
the canonical verifier, up to a prime-field algebra isomorphism. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Polynomial

theorem finite_adjoin_binary {p : Polynomial (ZMod 2)} (hp : p.Monic) :
    Finite (AdjoinRoot p) :=
  Finite.of_equiv (Fin p.natDegree → ZMod 2) (AdjoinRoot.powerBasis' hp).basis.equivFun.symm.toEquiv

/-- The algebraic quotient for the searched modulus has exactly the
verifier's prescribed number of elements. -/
theorem searchedModulus_field_card (h s : ℕ)
    (v : Vector (ZMod 2) (fieldExponent h s + 1))
    (hv : searchBinaryModulus (fieldExponent h s) = some v) :
    Nat.card (AdjoinRoot (polynomialFromWire v.get)) = 2 ^ fieldExponent h s := by
  obtain ⟨hm, _, hd⟩ := searchBinaryModulus_sound (fieldExponent_pos h s) hv
  let p := polynomialFromWire v.get
  let _ : Finite (AdjoinRoot p) := finite_adjoin_binary hm
  let b := (AdjoinRoot.powerBasis' hm).basis
  change Nat.card (AdjoinRoot p) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    Module.finrank_eq_card_basis b, Fintype.card_fin]
  change 2 ^ p.natDegree = _
  rw [show p.natDegree = _ from hd]

/-- The field chosen by the executable modulus search realizes the abstract
canonical field without changing its binary vector-space operations. -/
noncomputable def searchedModulus_realizes_verifierField (h s : ℕ)
    (v : Vector (ZMod 2) (fieldExponent h s + 1))
    (hv : searchBinaryModulus (fieldExponent h s) = some v) :
    AdjoinRoot (polynomialFromWire v.get) ≃ₐ[ZMod 2] verifierField h s := by
  obtain ⟨hm, hi, _⟩ := searchBinaryModulus_sound (fieldExponent_pos h s) hv
  let p := polynomialFromWire v.get
  letI : Fact (Irreducible p) := ⟨hi⟩
  letI : Finite (AdjoinRoot p) := finite_adjoin_binary hm
  letI : Fintype (AdjoinRoot p) := Fintype.ofFinite _
  letI : Fintype (verifierField h s) := Fintype.ofFinite _
  have hh : Fintype.card (AdjoinRoot p) = Fintype.card (verifierField h s) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (searchedModulus_field_card h s v hv).trans (verifierField_card h s).symm
  exact FiniteField.algEquivOfCardEq 2 hh

end Papers.LowTotalDegree.Tuple
