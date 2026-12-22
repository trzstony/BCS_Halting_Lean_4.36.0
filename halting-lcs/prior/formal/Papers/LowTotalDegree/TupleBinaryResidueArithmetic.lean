module

public import Papers.LowTotalDegree.TupleBinaryFieldRealization
import Mathlib.Tactic

/-! Concrete coefficient-vector arithmetic for a searched monic modulus.
Multiplication materializes the convolution, then uses the checked dense
remainder. Its meaning is exact multiplication in the modulus quotient. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Polynomial

variable {F : Type} [Field F] {e : ℕ}

/-- Coefficients of a normal residue are zero outside the degree bound. -/
def residueCoeff (v : Vector F e) (j : ℕ) : F :=
  if hj : j < e then v.get ⟨j, hj⟩ else 0

noncomputable def residuePolynomial (v : Vector F e) : Polynomial F :=
  ∑ i : Fin e, C (v.get i) * X ^ i.val

theorem residuePolynomial_coeff (v : Vector F e) (j : ℕ) :
    (residuePolynomial v).coeff j = residueCoeff v j := by
  classical
  simp only [residuePolynomial, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hj : j < e
  · rw [residueCoeff, dite_eq_left hj, sum_eq_single (⟨j, hj⟩ : Fin e)]
    · simp
    · intro b _ hb
      exact ite_eq_right (fun he => hb (Fin.ext he.symm))
    · simp
  · rw [residueCoeff, dite_eq_right hj]
    refine sum_eq_zero fun b _ => ite_eq_right ?_
    intro he
    exact hj (he.symm ▸ b.isLt)

def residueAdd (u v : Vector F e) : Vector F e :=
  Vector.ofFn (fun i => u.get i + v.get i)

theorem residueAdd_exact (u v : Vector F e) :
    residuePolynomial (residueAdd u v) = residuePolynomial u + residuePolynomial v := by
  ext j
  simp only [coeff_add, residuePolynomial_coeff]
  by_cases hj : j < e
  · simp only [residueCoeff, dite_eq_left hj]
    change (Vector.ofFn (fun i => u.get i + v.get i))[j] = _
    exact Vector.getElem_ofFn hj
  · simp [residueCoeff, hj]

/-- Classical dense convolution, with a common padded array for field
multiplication and reduction. -/
def residueConvolution (u v : Vector F e) : Vector F (2 * e + 1) :=
  Vector.ofFn (fun i =>
    ∑ ab ∈ Finset.antidiagonal i.val, residueCoeff u ab.1 * residueCoeff v ab.2)

theorem residueConvolution_exact (u v : Vector F e) :
    polynomialFromWire (residueConvolution u v).get =
      residuePolynomial u * residuePolynomial v := by
  ext j
  rw [polynomialFromWire_coeff, coeff_mul]
  simp only [residuePolynomial_coeff]
  by_cases hj : j < 2 * e + 1
  · rw [wireCoeff, dite_eq_left hj]
    change (Vector.ofFn (fun i : Fin (2 * e + 1) =>
      ∑ ab ∈ Finset.antidiagonal i.val, residueCoeff u ab.1 * residueCoeff v ab.2))[j] = _
    exact Vector.getElem_ofFn hj
  · rw [wireCoeff, dite_eq_right hj]
    symm
    refine sum_eq_zero fun ab hab => ?_
    have he := Finset.mem_antidiagonal.mp hab
    by_cases h₁ : ab.1 < e
    · have h₂ : ¬ab.2 < e := by omega
      simp [residueCoeff, h₂]
    · simp [residueCoeff, h₁]

def residueTruncate (v : Vector F (2 * e + 1)) : Vector F e :=
  Vector.ofFn (fun i => v.get ⟨i.val, by have := i.isLt; omega⟩)

theorem residueTruncate_exact (v : Vector F (2 * e + 1))
    (h : ∀ i : Fin (2 * e + 1), e ≤ i.val → v.get i = 0) :
    residuePolynomial (residueTruncate v) = polynomialFromWire v.get := by
  ext j
  rw [residuePolynomial_coeff, polynomialFromWire_coeff]
  by_cases hj : j < e
  · have h' : j < 2 * e + 1 := by omega
    rw [residueCoeff, wireCoeff, dite_eq_left hj, dite_eq_left h']
    change (Vector.ofFn (fun i : Fin e => v.get ⟨i.val, by have := i.isLt; omega⟩))[j] = _
    exact Vector.getElem_ofFn hj
  · by_cases h' : j < 2 * e + 1
    · simp only [residueCoeff, wireCoeff, dite_eq_right hj, dite_eq_left h']
      exact (h ⟨j, h'⟩ (Nat.le_of_not_gt hj)).symm
    · simp [residueCoeff, wireCoeff, hj, h']

/-- Multiplication in the fixed-width binary-field representation. -/
def residueMul (modulus : Vector F (e + 1)) (u v : Vector F e) : Vector F e :=
  residueTruncate (vectorRemainder modulus.get (by omega) (residueConvolution u v))

theorem residueMul_remainder (modulus : Vector F (e + 1)) (u v : Vector F e)
    (hm : modulus.get (Fin.last e) = 1)
    (hb : (polynomialFromWire modulus.get).Monic)
    (hd : (polynomialFromWire modulus.get).degree = e) :
    residuePolynomial (residueMul modulus u v) =
      (residuePolynomial u * residuePolynomial v) %ₘ polynomialFromWire modulus.get := by
  unfold residueMul
  rw [residueTruncate_exact, vectorRemainder_exact _ _ hm _ hb hd, residueConvolution_exact]
  intro i hi
  unfold vectorRemainder
  rw [vectorRemainderLoop_exact]
  have hz (j : Fin (2 * e + 1)) (hj : e + (2 * e + 1 - e) ≤ j.val) :
      (residueConvolution u v).get j = 0 := False.elim (by omega)
  exact wireRemainderLoop_zero modulus.get hm _ _ _ hz i hi

/-- Quotient decoding preserves the concrete addition and multiplication. -/
noncomputable def residueDecode (modulus : Vector F (e + 1)) (u : Vector F e) :
    AdjoinRoot (polynomialFromWire modulus.get) :=
  AdjoinRoot.mk _ (residuePolynomial u)

theorem residueAdd_decode (modulus : Vector F (e + 1)) (u v : Vector F e) :
    residueDecode modulus (residueAdd u v) = residueDecode modulus u + residueDecode modulus v := by
  simp [residueDecode, residueAdd_exact]

theorem residueMul_decode (modulus : Vector F (e + 1)) (u v : Vector F e)
    (hm : modulus.get (Fin.last e) = 1)
    (hb : (polynomialFromWire modulus.get).Monic)
    (hd : (polynomialFromWire modulus.get).degree = e) :
    residueDecode modulus (residueMul modulus u v) =
      residueDecode modulus u * residueDecode modulus v := by
  rw [residueDecode, residueMul_remainder modulus u v hm hb hd]
  simp only [residueDecode, ← map_mul]
  have he := modByMonic_add_div (residuePolynomial u * residuePolynomial v)
    (polynomialFromWire modulus.get)
  conv_rhs => rw [← he]
  simp

end Papers.LowTotalDegree.Tuple
