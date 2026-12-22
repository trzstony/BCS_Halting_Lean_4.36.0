module

public import Papers.LowTotalDegree.BCSHalting.GaussianRationalGroupAlgebra
public import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic

/-! Primitive-recursive codes for raw Gaussian rationals, using only
natural-number operations. A rational code stores a difference of two
natural numerators and a positive denominator minus one. Nothing in the
runtime checker depends on normalization of abstract rational numbers. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianCodes

open GaussianRationalGroupAlgebra

abbrev RatCode := ℕ × ℕ × ℕ

def denominator (x : RatCode) : ℕ := x.2.2 + 1

def ratValue (x : RatCode) : ℚ := ((x.1 : ℚ) - (x.2.1 : ℚ)) / (denominator x : ℚ)

def ofRat (r : ℚ) : RatCode := (r.num.toNat, (-r.num).toNat, r.den - 1)

theorem ratValue_ofRat (r : ℚ) : ratValue (ofRat r) = r := by
  have hD : denominator (ofRat r) = r.den :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr r.den_ne_zero)
  unfold ratValue
  rw [hD]
  change ((r.num.toNat : ℚ) - ((-r.num).toNat : ℚ)) / r.den = r
  have h : (r.num.toNat : ℚ) - ((-r.num).toNat : ℚ) = (r.num : ℚ) := by
    exact_mod_cast r.num.toNat_sub_toNat_neg
  rw [h, r.num_div_den]

def zeroCode : RatCode := (0, 0, 0)
def oneCode : RatCode := (1, 0, 0)

def negCode (x : RatCode) : RatCode := (x.2.1, x.1, x.2.2)

def addCode (x y : RatCode) : RatCode :=
  (x.1 * denominator y + y.1 * denominator x,
    x.2.1 * denominator y + y.2.1 * denominator x,
    denominator x * denominator y - 1)

def mulCode (x y : RatCode) : RatCode :=
  (x.1 * y.1 + x.2.1 * y.2.1, x.1 * y.2.1 + x.2.1 * y.1,
    denominator x * denominator y - 1)

@[simp] theorem ratValue_zero : ratValue zeroCode = 0 := by simp [ratValue, zeroCode]
@[simp] theorem ratValue_one : ratValue oneCode = 1 := by norm_num [ratValue, oneCode, denominator]

@[simp] theorem ratValue_neg (x : RatCode) : ratValue (negCode x) = -ratValue x := by
  unfold ratValue negCode denominator
  ring

private theorem mul_den_pos (x y : RatCode) : 1 ≤ denominator x * denominator y := by
  change 0 < denominator x * denominator y
  unfold denominator
  positivity

@[simp] theorem ratValue_add (x y : RatCode) :
    ratValue (addCode x y) = ratValue x + ratValue y := by
  have hD : denominator (addCode x y) = denominator x * denominator y :=
    Nat.sub_add_cancel (mul_den_pos x y)
  have hx : (denominator x : ℚ) ≠ 0 := by unfold denominator; positivity
  have hy : (denominator y : ℚ) ≠ 0 := by unfold denominator; positivity
  unfold ratValue
  rw [hD]
  simp only [addCode, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

@[simp] theorem ratValue_mul (x y : RatCode) :
    ratValue (mulCode x y) = ratValue x * ratValue y := by
  have hD : denominator (mulCode x y) = denominator x * denominator y :=
    Nat.sub_add_cancel (mul_den_pos x y)
  have hx : (denominator x : ℚ) ≠ 0 := by unfold denominator; positivity
  have hy : (denominator y : ℚ) ≠ 0 := by unfold denominator; positivity
  unfold ratValue
  rw [hD]
  simp only [mulCode, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

def ratZero (x : RatCode) : Bool := decide (x.1 = x.2.1)
def ratNonneg (x : RatCode) : Bool := decide (x.2.1 ≤ x.1)

theorem ratZero_spec (x : RatCode) : ratZero x = true ↔ ratValue x = 0 := by
  rw [ratZero, decide_eq_true_eq, ratValue, div_eq_zero_iff,
    or_iff_left (show (denominator x : ℚ) ≠ 0 by unfold denominator; positivity), sub_eq_zero]
  exact_mod_cast Iff.rfl

theorem ratNonneg_spec (x : RatCode) : ratNonneg x = true ↔ 0 ≤ ratValue x := by
  rw [ratNonneg, decide_eq_true_eq, ratValue,
    le_div_iff₀ (show (0 : ℚ) < denominator x by unfold denominator; positivity),
    zero_mul, sub_nonneg]
  exact_mod_cast Iff.rfl

abbrev Code := RatCode × RatCode

def value (x : Code) : Gaussian := ⟨ratValue x.1, ratValue x.2⟩

def encode (x : Gaussian) : Code := (ofRat x.re, ofRat x.im)

theorem value_encode (x : Gaussian) : value (encode x) = x := by
  ext <;> simp [value, encode, ratValue_ofRat]

def zeroG : Code := (zeroCode, zeroCode)
def oneG : Code := (oneCode, zeroCode)
def scale (r : RatCode) (x : Code) : Code := (mulCode r x.1, mulCode r x.2)
def add (x y : Code) : Code := (addCode x.1 y.1, addCode x.2 y.2)
def neg (x : Code) : Code := (negCode x.1, negCode x.2)
def conj (x : Code) : Code := (x.1, negCode x.2)
def mul (x y : Code) : Code :=
  (addCode (mulCode x.1 y.1) (negCode (mulCode x.2 y.2)),
    addCode (mulCode x.1 y.2) (mulCode x.2 y.1))
def isZero (x : Code) : Bool := ratZero x.1 && ratZero x.2

@[simp] theorem value_zero : value zeroG = 0 := by ext <;> simp [value, zeroG]
@[simp] theorem value_one : value oneG = 1 := by ext <;> simp [value, oneG]
@[simp] theorem value_add (x y : Code) : value (add x y) = value x + value y := by
  ext <;> simp [value, add]
@[simp] theorem value_neg (x : Code) : value (neg x) = -value x := by
  ext <;> simp [value, neg]
@[simp] theorem value_conj (x : Code) : value (conj x) = star (value x) := by
  ext <;> simp [value, conj]
@[simp] theorem value_mul (x y : Code) : value (mul x y) = value x * value y := by
  ext <;> simp [value, mul]
@[simp] theorem value_scale (r : RatCode) (x : Code) :
    value (scale r x) = ratValue r • value x := by
  ext <;> simp [value, scale, smul_eq_mul]

theorem isZero_spec (x : Code) : isZero x = true ↔ value x = 0 := by
  simp [isZero, ratZero_spec, QuadraticAlgebra.ext_iff, value]

end Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianCodes
