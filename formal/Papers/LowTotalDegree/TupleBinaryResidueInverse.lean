module

public import Papers.LowTotalDegree.TupleBinaryResidueArithmetic
import Mathlib.Tactic

/-! Canonical residue vectors are in bijection with the modulus quotient.
This makes even a straightforward finite search for inverses executable, with
at most one trial per field element. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Polynomial

variable {F : Type} [Field F] {e : ℕ}

theorem residuePolynomial_degree (v : Vector F e) : (residuePolynomial v).degree < e := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  simp [residuePolynomial_coeff, residueCoeff, Nat.not_lt_of_le hj]

theorem residueDecode_injective (modulus : Vector F (e + 1))
    (hd : (polynomialFromWire modulus.get).degree = e) :
    Function.Injective (residueDecode modulus) := by
  intro u v huv
  have hsub : polynomialFromWire modulus.get ∣ residuePolynomial u - residuePolynomial v :=
    AdjoinRoot.mk_eq_mk.mp huv
  have hz := eq_zero_of_dvd_of_degree_lt hsub (by
    rw [hd]
    exact (degree_sub_le _ _).trans_lt
      (max_lt (residuePolynomial_degree u) (residuePolynomial_degree v)))
  have he := sub_eq_zero.mp hz
  apply Vector.ext
  intro j hj
  have hh := congrArg (fun p : Polynomial F => p.coeff j) he
  change u.get ⟨j, hj⟩ = v.get ⟨j, hj⟩
  simpa only [residuePolynomial_coeff, residueCoeff, dite_eq_left hj] using hh

theorem residueDecode_surjective (modulus : Vector F (e + 1))
    (hm : (polynomialFromWire modulus.get).Monic)
    (hd : (polynomialFromWire modulus.get).degree = e) :
    Function.Surjective (residueDecode modulus) := by
  intro y
  let p := polynomialFromWire modulus.get
  let q := AdjoinRoot.modByMonicHom hm y
  have hq : q.degree < e := by
    obtain ⟨w, hw⟩ := AdjoinRoot.mk_surjective (g := p) y
    change (AdjoinRoot.modByMonicHom hm y).degree < e
    rw [← hw, AdjoinRoot.modByMonicHom_mk, ← hd]
    exact degree_modByMonic_lt _ hm
  let v : Vector F e := Vector.ofFn fun i => q.coeff i.val
  have he : residuePolynomial v = q := by
    ext j
    rw [residuePolynomial_coeff, residueCoeff]
    split_ifs with hj
    · change (Vector.ofFn (fun i : Fin e => q.coeff i.val))[j] = _
      exact Vector.getElem_ofFn hj
    · exact ((degree_lt_iff_coeff_zero q e).mp hq j (Nat.le_of_not_gt hj)).symm
  exact ⟨v, by rw [residueDecode, he]; exact AdjoinRoot.mk_leftInverse hm y⟩

def residueZero (F : Type) [Zero F] (e : ℕ) : Vector F e := Vector.replicate e 0

def residueOne (F : Type) [Zero F] [One F] (e : ℕ) : Vector F e :=
  Vector.ofFn fun i => if i.val = 0 then 1 else 0

theorem residueZero_decode (modulus : Vector F (e + 1)) :
    residueDecode modulus (residueZero F e) = 0 := by
  have h : residuePolynomial (residueZero F e) = 0 := by
    ext j
    rw [residuePolynomial_coeff, residueCoeff, coeff_zero]
    split_ifs
    · exact Vector.getElem_replicate _
    · rfl
  simp [residueDecode, h]

theorem residueOne_decode (modulus : Vector F (e + 1)) (he : 0 < e) :
    residueDecode modulus (residueOne F e) = 1 := by
  have h : residuePolynomial (residueOne F e) = 1 := by
    ext j
    rw [residuePolynomial_coeff, residueCoeff, coeff_one]
    by_cases hj : j < e
    · rw [dite_eq_left hj]
      change (Vector.ofFn (fun i : Fin e => if i.val = 0 then (1 : F) else 0))[j] = _
      exact Vector.getElem_ofFn hj
    · have hz : j ≠ 0 := by omega
      simp [hj, hz]
  simp [residueDecode, h]

/-- No modular exponentiation subroutine is needed: search all binary residues
for a multiplicative inverse, and return zero if there is none. -/
def residueInv (modulus : Vector (ZMod 2) (e + 1)) (u : Vector (ZMod 2) e) : Vector (ZMod 2) e :=
  Option.getD ((binaryTailVectors e).find?
    (fun v => decide (residueMul modulus u v = residueOne (ZMod 2) e))) (residueZero (ZMod 2) e)

theorem residueInv_decode (modulus : Vector (ZMod 2) (e + 1)) (u : Vector (ZMod 2) e)
    [Fact (Irreducible (polynomialFromWire modulus.get))] (he : 0 < e)
    (hLead : modulus.get (Fin.last e) = 1)
    (hm : (polynomialFromWire modulus.get).Monic)
    (hd : (polynomialFromWire modulus.get).degree = e) :
    residueDecode modulus (residueInv modulus u) = (residueDecode modulus u)⁻¹ := by
  classical
  let pred (v : Vector (ZMod 2) e) := decide (residueMul modulus u v = residueOne (ZMod 2) e)
  let a := residueDecode modulus u
  have htest (v : Vector (ZMod 2) e) :
      pred v = true ↔ a * residueDecode modulus v = 1 := by
    simp only [pred, decide_eq_true_eq]
    rw [← residueMul_decode modulus u v hLead hm hd, ← residueOne_decode modulus he]
    constructor
    · exact congrArg (residueDecode modulus)
    · intro heq
      exact residueDecode_injective modulus hd heq
  change residueDecode modulus (((binaryTailVectors e).find? pred).getD
    (residueZero (ZMod 2) e)) = a⁻¹
  by_cases h : a = 0
  · have hn : (binaryTailVectors e).find? pred = none := List.find?_eq_none.mpr (fun v _ hv => by
      have hv' := (htest v).mp hv
      rw [h, zero_mul] at hv'
      exact zero_ne_one hv')
    simp [hn, h, residueZero_decode]
  · obtain ⟨v, hv⟩ := residueDecode_surjective modulus hm hd a⁻¹
    have ht : pred v := (htest v).mpr (by rw [hv, mul_inv_cancel₀ h])
    cases hh : (binaryTailVectors e).find? pred with
    | none => exact False.elim ((List.find?_eq_none.mp hh) v (binaryTailVectors_complete _ _) ht)
    | some v' =>
      have hp := (htest v').mp (List.find?_some hh)
      change residueDecode modulus v' = a⁻¹
      apply (mul_left_cancel₀ h)
      exact hp.trans (mul_inv_cancel₀ h).symm

end Papers.LowTotalDegree.Tuple
