module

public import Papers.LowTotalDegree.TupleVerifierWireSize
public import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Tactic

/-! Existence of a degree-exact binary modulus and a polynomial bound on
trial-divisor enumeration. This counts candidates, without asserting a
bit-level implementation of the test or the source circuit construction. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Polynomial

/-- There actually exists a monic irreducible modulus of the degree prescribed
by the field choice; its quotient supplies the power-of-two field. -/
theorem verifierField_has_modulus (h s : ℕ) :
    ∃ p : Polynomial (ZMod 2), p.Monic ∧ Irreducible p ∧ p.natDegree = fieldExponent h s := by
  let P := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (verifierField h s)
  have hDim : P.dim = fieldExponent h s := by
    calc
      _ = Fintype.card (Fin P.dim) := (Fintype.card_fin _).symm
      _ = Module.finrank (ZMod 2) (verifierField h s) := (Module.finrank_eq_card_basis P.basis).symm
      _ = _ := GaloisField.finrank 2 (Nat.ne_of_gt (fieldExponent_pos h s))
  refine ⟨minpoly (ZMod 2) P.gen, minpoly.monic P.isIntegral_gen,
    minpoly.irreducible P.isIntegral_gen, ?_⟩
  rw [P.natDegree_minpoly, hDim]

/-- The exact candidate enumeration by binary low coefficients. -/
noncomputable def monicBinaryCandidate {k : ℕ} (tail : Fin k → ZMod 2) : Polynomial (ZMod 2) :=
  X ^ k + ∑ j, C (tail j) * X ^ (j : ℕ)

theorem monicBinaryCandidate_surjective {p : Polynomial (ZMod 2)} (hp : p.Monic) :
    monicBinaryCandidate (fun j : Fin p.natDegree => p.coeff j) = p := by
  have hsum := p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self p.natDegree)
  rw [Finset.sum_range_succ] at hsum
  have hc : p.coeff p.natDegree = 1 := hp
  rw [hc, map_one, one_mul] at hsum
  unfold monicBinaryCandidate
  rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j), add_comm]
  exact hsum.symm

/-- Checking nonzero remainders is exactly the irreducibility test on the
enumerated positive-degree monic divisors up to half the candidate degree. -/
theorem verifierField_trial_remainder_iff {p : Polynomial (ZMod 2)} (hp : p.Monic) (hp₁ : p ≠ 1) :
    Irreducible p ↔
      ∀ q : Polynomial (ZMod 2), q.Monic → q.natDegree ∈ Finset.Ioc 0 (p.natDegree / 2) →
        p %ₘ q ≠ 0 := by
  rw [hp.irreducible_iff_lt_natDegree_lt hp₁]
  simp only [ne_eq]
  constructor
  · intro h q hq hdeg hn
    exact h q hq hdeg ((modByMonic_eq_zero_iff_dvd hq).mp hn)
  · intro h q hq hdeg hn
    exact h q hq hdeg ((modByMonic_eq_zero_iff_dvd hq).mpr hn)

/-- Number of monic binary polynomials of degree (j), where the leading bit
is fixed and the (j) remaining bits vary independently. -/
theorem card_modulus_tail (j : ℕ) : Fintype.card (Fin j → ZMod 2) = 2 ^ j := by
  simp [ZMod.card]

theorem sum_binary_modulus_tails (k : ℕ) : (∑ j ∈ Finset.range k, 2 ^ j) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ n hn =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Even testing all smaller-degree monic binary polynomials against every
candidate needs fewer than (q^2) division tests, which is polynomial in
the number of wire coordinates. -/
theorem verifierField_trial_division_count {h s : ℕ} (hs : s ≤ h) :
    2 ^ fieldExponent h s * (∑ j ∈ Finset.range (fieldExponent h s), 2 ^ j) ≤
      (25600 * (h + 1)) ^ 2 := by
  have hq := fieldPower_linear hs
  have hd := sum_binary_modulus_tails (fieldExponent h s)
  exact (Nat.mul_le_mul hq.le (show (∑ j ∈ Finset.range (fieldExponent h s), 2 ^ j) ≤
    25600 * (h + 1) by omega)).trans (by rw [pow_two])

end Papers.LowTotalDegree.Tuple
