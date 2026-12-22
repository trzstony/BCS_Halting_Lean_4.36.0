module

public import Papers.LowTotalDegree.TupleBinaryResidueInverse
import Mathlib.Tactic

/-! Package all executable residue operations into the field interface used
by the typed answer verifier. Algebraic certification takes place through
the injective map to the searched polynomial quotient. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Polynomial
open scoped NNRat

variable {e : ℕ}

local notation "Bits" => Vector (ZMod 2) e

def residueNeg (u : Bits) : Bits := Vector.ofFn fun i => -u.get i

def residueSub (u v : Bits) : Bits := residueAdd u (residueNeg v)

theorem residueNeg_decode (modulus : Vector (ZMod 2) (e + 1)) (u : Bits) :
    residueDecode modulus (residueNeg u) = -residueDecode modulus u := by
  have h : residuePolynomial (residueNeg u) = -residuePolynomial u := by
    ext j
    rw [coeff_neg, residuePolynomial_coeff, residuePolynomial_coeff]
    by_cases hj : j < e
    · simp only [residueCoeff, dite_eq_left hj]
      change (Vector.ofFn (fun i => -u.get i))[j] = _
      exact Vector.getElem_ofFn hj
    · simp [residueCoeff, hj]
  simp [residueDecode, h]

def residueDiv (m : Vector (ZMod 2) (e + 1)) (u v : Bits) : Bits := residueMul m u (residueInv m v)

def residueNat (e : ℕ) : ℕ → Vector (ZMod 2) e
  | 0 => residueZero (ZMod 2) e
  | n + 1 => residueAdd (residueNat e n) (residueOne (ZMod 2) e)

def residueInt (e : ℕ) : ℤ → Vector (ZMod 2) e
  | .ofNat n => residueNat e n
  | .negSucc n => residueNeg (residueNat e (n + 1))

def residuePow (m : Vector (ZMod 2) (e + 1)) (u : Bits) : ℕ → Bits
  | 0 => residueOne (ZMod 2) e
  | n + 1 => residueMul m (residuePow m u n) u

def residueZPow (m : Vector (ZMod 2) (e + 1)) (u : Bits) : ℤ → Bits
  | .ofNat n => residuePow m u n
  | .negSucc n => residueInv m (residuePow m u (n + 1))

def residueNNRat (m : Vector (ZMod 2) (e + 1)) (q : ℚ≥0) : Bits :=
  residueDiv m (residueNat e q.num) (residueNat e q.den)

def residueRat (m : Vector (ZMod 2) (e + 1)) (q : ℚ) : Bits :=
  residueDiv m (residueInt e q.num) (residueNat e q.den)

theorem residueNat_decode (m : Vector (ZMod 2) (e + 1)) (he : 0 < e) (n : ℕ) :
    residueDecode m (residueNat e n) = (n : AdjoinRoot (polynomialFromWire m.get)) := by
  induction n with
  | zero => simpa only [residueNat, Nat.cast_zero] using residueZero_decode m
  | succ n ih => rw [residueNat, residueAdd_decode, ih, residueOne_decode m he, Nat.cast_succ]

theorem residueInt_decode (m : Vector (ZMod 2) (e + 1)) (he : 0 < e) (n : ℤ) :
    residueDecode m (residueInt e n) = (n : AdjoinRoot (polynomialFromWire m.get)) := by
  cases n with
  | ofNat n => exact (residueNat_decode m he n).trans (Int.cast_natCast n).symm
  | negSucc n => rw [residueInt, residueNeg_decode, residueNat_decode m he, Int.cast_negSucc]

theorem residuePow_decode (m : Vector (ZMod 2) (e + 1)) (he : 0 < e)
    (hl : m.get (Fin.last e) = 1) (hm : (polynomialFromWire m.get).Monic)
    (hd : (polynomialFromWire m.get).degree = e) (u : Bits) (n : ℕ) :
    residueDecode m (residuePow m u n) = residueDecode m u ^ n := by
  induction n with
  | zero => simpa only [residuePow, pow_zero] using residueOne_decode m he
  | succ n ih => rw [residuePow, residueMul_decode m _ _ hl hm hd, ih, pow_succ]

variable (modulus : Vector (ZMod 2) (e + 1))
variable [Fact (Irreducible (polynomialFromWire modulus.get))]

theorem residueDiv_decode (he : 0 < e) (hl : modulus.get (Fin.last e) = 1)
    (hm : (polynomialFromWire modulus.get).Monic)
    (hd : (polynomialFromWire modulus.get).degree = e) (u v : Bits) :
    residueDecode modulus (residueDiv modulus u v) =
      residueDecode modulus u / residueDecode modulus v := by
  rw [residueDiv, residueMul_decode modulus _ _ hl hm hd, residueInv_decode modulus v he hl hm hd,
    div_eq_mul_inv]

theorem residueZPow_decode (he : 0 < e) (hl : modulus.get (Fin.last e) = 1)
    (hm : (polynomialFromWire modulus.get).Monic)
    (hd : (polynomialFromWire modulus.get).degree = e) (u : Bits) (n : ℤ) :
    residueDecode modulus (residueZPow modulus u n) = residueDecode modulus u ^ n := by
  cases n with
  | ofNat n =>
    exact (residuePow_decode modulus he hl hm hd u n).trans
      (zpow_natCast (residueDecode modulus u) n).symm
  | negSucc n =>
    rw [residueZPow, residueInv_decode modulus _ he hl hm hd,
      residuePow_decode modulus he hl hm hd, zpow_negSucc]

/-- A field record whose computational fields are coefficient-vector programs;
the quotient field itself is used only to certify the laws. -/
@[instance_reducible] noncomputable def certifiedBinaryField (he : 0 < e)
    (hl : modulus.get (Fin.last e) = 1)
    (hm : (polynomialFromWire modulus.get).Monic)
    (hd : (polynomialFromWire modulus.get).degree = e) : Field Bits := by
  letI : Zero Bits := ⟨residueZero (ZMod 2) e⟩
  letI : One Bits := ⟨residueOne (ZMod 2) e⟩
  letI : Add Bits := ⟨residueAdd⟩
  letI : Mul Bits := ⟨residueMul modulus⟩
  letI : Neg Bits := ⟨residueNeg⟩
  letI : Sub Bits := ⟨residueSub⟩
  letI : Inv Bits := ⟨residueInv modulus⟩
  letI : Div Bits := ⟨residueDiv modulus⟩
  letI : NatCast Bits := ⟨residueNat e⟩
  letI : IntCast Bits := ⟨residueInt e⟩
  letI : NNRatCast Bits := ⟨residueNNRat modulus⟩
  letI : RatCast Bits := ⟨residueRat modulus⟩
  letI : Pow Bits ℕ := ⟨residuePow modulus⟩
  letI : Pow Bits ℤ := ⟨residueZPow modulus⟩
  letI : SMul ℕ Bits := ⟨fun n x => residueMul modulus (residueNat e n) x⟩
  letI : SMul ℤ Bits := ⟨fun n x => residueMul modulus (residueInt e n) x⟩
  letI : SMul ℚ≥0 Bits := ⟨fun n x => residueMul modulus (residueNNRat modulus n) x⟩
  letI : SMul ℚ Bits := ⟨fun n x => residueMul modulus (residueRat modulus n) x⟩
  have hn (q : ℚ≥0) : residueDecode modulus (residueNNRat modulus q) = q := by
    rw [residueNNRat, residueDiv_decode modulus he hl hm hd, residueNat_decode modulus he,
      residueNat_decode modulus he, NNRat.cast_def]
  have hr (q : ℚ) : residueDecode modulus (residueRat modulus q) = q := by
    rw [residueRat, residueDiv_decode modulus he hl hm hd, residueInt_decode modulus he,
      residueNat_decode modulus he, Rat.cast_def]
  refine (residueDecode_injective modulus hd).field (residueDecode modulus)
    (residueZero_decode modulus) (residueOne_decode modulus he) (residueAdd_decode modulus)
    (residueMul_decode modulus · · hl hm hd) (residueNeg_decode modulus) ?_
    (residueInv_decode modulus · he hl hm hd) (residueDiv_decode modulus he hl hm hd)
    ?_ ?_ ?_ ?_ (residuePow_decode modulus he hl hm hd) (residueZPow_decode modulus he hl hm hd)
    (residueNat_decode modulus he) (residueInt_decode modulus he) hn hr
  · intro x y
    change residueDecode modulus (residueSub x y) = _
    rw [residueSub, residueAdd_decode, residueNeg_decode, sub_eq_add_neg]
  · intro n x
    change residueDecode modulus (residueMul modulus (residueNat e n) x) = _
    rw [residueMul_decode modulus _ _ hl hm hd, residueNat_decode modulus he, nsmul_eq_mul]
  · intro n x
    change residueDecode modulus (residueMul modulus (residueInt e n) x) = _
    rw [residueMul_decode modulus _ _ hl hm hd, residueInt_decode modulus he, zsmul_eq_mul]
  · intro n x
    change residueDecode modulus (residueMul modulus (residueNNRat modulus n) x) = _
    rw [residueMul_decode modulus _ _ hl hm hd, hn, NNRat.smul_def]
  · intro n x
    change residueDecode modulus (residueMul modulus (residueRat modulus n) x) = _
    rw [residueMul_decode modulus _ _ hl hm hd, hr, Rat.smul_def]

/-- Materialize exactly the computational fields of the certified record.
Only its proof fields depend on the noncomputable quotient decoder. -/
@[instance_reducible] def executableBinaryField (he : 0 < e) (hl : modulus.get (Fin.last e) = 1)
    (hm : (polynomialFromWire modulus.get).Monic)
    (hd : (polynomialFromWire modulus.get).degree = e) : Field Bits :=
  { zero := residueZero (ZMod 2) e
    one := residueOne (ZMod 2) e
    add := residueAdd
    mul := residueMul modulus
    neg := residueNeg
    sub := residueSub
    inv := residueInv modulus
    div := residueDiv modulus
    natCast := residueNat e
    intCast := residueInt e
    nnratCast := residueNNRat modulus
    ratCast := residueRat modulus
    npow := fun n x => residuePow modulus x n
    zpow := fun n x => residueZPow modulus x n
    nsmul := fun n x => residueMul modulus (residueNat e n) x
    zsmul := fun n x => residueMul modulus (residueInt e n) x
    nnqsmul := fun n x => residueMul modulus (residueNNRat modulus n) x
    qsmul := fun n x => residueMul modulus (residueRat modulus n) x
    add_assoc := by
      exact (certifiedBinaryField modulus he hl hm hd).add_assoc
    zero_add := by
      exact (certifiedBinaryField modulus he hl hm hd).zero_add
    add_zero := by
      exact (certifiedBinaryField modulus he hl hm hd).add_zero
    nsmul_zero := by
      exact (certifiedBinaryField modulus he hl hm hd).nsmul_zero
    nsmul_succ := by
      exact (certifiedBinaryField modulus he hl hm hd).nsmul_succ
    add_comm := by
      exact (certifiedBinaryField modulus he hl hm hd).add_comm
    mul_assoc := by
      exact (certifiedBinaryField modulus he hl hm hd).mul_assoc
    one_mul := by
      exact (certifiedBinaryField modulus he hl hm hd).one_mul
    mul_one := by
      exact (certifiedBinaryField modulus he hl hm hd).mul_one
    npow_zero := by
      exact (certifiedBinaryField modulus he hl hm hd).npow_zero
    npow_succ := by
      exact (certifiedBinaryField modulus he hl hm hd).npow_succ
    zero_mul := by
      exact (certifiedBinaryField modulus he hl hm hd).zero_mul
    mul_zero := by
      exact (certifiedBinaryField modulus he hl hm hd).mul_zero
    left_distrib := by
      exact (certifiedBinaryField modulus he hl hm hd).left_distrib
    right_distrib := by
      exact (certifiedBinaryField modulus he hl hm hd).right_distrib
    natCast_zero := by
      exact (certifiedBinaryField modulus he hl hm hd).natCast_zero
    natCast_succ := by
      exact (certifiedBinaryField modulus he hl hm hd).natCast_succ
    sub_eq_add_neg := by
      exact (certifiedBinaryField modulus he hl hm hd).sub_eq_add_neg
    zsmul_zero' := by
      exact (certifiedBinaryField modulus he hl hm hd).zsmul_zero'
    zsmul_succ' := by
      exact (certifiedBinaryField modulus he hl hm hd).zsmul_succ'
    zsmul_neg' := by
      exact (certifiedBinaryField modulus he hl hm hd).zsmul_neg'
    neg_add_cancel := by
      exact (certifiedBinaryField modulus he hl hm hd).neg_add_cancel
    intCast_ofNat := by
      exact (certifiedBinaryField modulus he hl hm hd).intCast_ofNat
    intCast_negSucc := by
      exact (certifiedBinaryField modulus he hl hm hd).intCast_negSucc
    mul_comm := by
      exact (certifiedBinaryField modulus he hl hm hd).mul_comm
    div_eq_mul_inv := by
      exact (certifiedBinaryField modulus he hl hm hd).div_eq_mul_inv
    zpow_zero' := by
      exact (certifiedBinaryField modulus he hl hm hd).zpow_zero'
    zpow_succ' := by
      exact (certifiedBinaryField modulus he hl hm hd).zpow_succ'
    zpow_neg' := by
      exact (certifiedBinaryField modulus he hl hm hd).zpow_neg'
    exists_pair_ne := by
      exact (certifiedBinaryField modulus he hl hm hd).exists_pair_ne
    mul_inv_cancel := by
      exact (certifiedBinaryField modulus he hl hm hd).mul_inv_cancel
    inv_zero := by
      exact (certifiedBinaryField modulus he hl hm hd).inv_zero
    nnratCast_def := by
      exact (certifiedBinaryField modulus he hl hm hd).nnratCast_def
    nnqsmul_def := by
      exact (certifiedBinaryField modulus he hl hm hd).nnqsmul_def
    ratCast_def := by
      exact (certifiedBinaryField modulus he hl hm hd).ratCast_def
    qsmul_def := by
      exact (certifiedBinaryField modulus he hl hm hd).qsmul_def }

end Papers.LowTotalDegree.Tuple
