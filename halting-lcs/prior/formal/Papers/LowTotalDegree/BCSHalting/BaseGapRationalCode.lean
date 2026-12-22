module

public import Papers.LowTotalDegree.BCSHalting.PrimitivePrecisionBudget
public import Papers.LowTotalDegree.BCSHalting.BaseGapArithmetic
import Mathlib.Tactic

/-! Primitive-recursive evaluation of the compiler's exact rational gap
once the certificate depth and the finite incidence counts are known. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseGapRationalCode

open Primrec PrimitiveGaussianCodes PrimitiveGaussianRecursion PrimitivePrecisionBudget
open BaseGapArithmetic

def divideNat (r : RatCode) (m : ℕ) : RatCode := (r.1, r.2.1, denominator r * m - 1)

theorem divideNat_value (r : RatCode) {m : ℕ} (hm : 0 < m) :
    ratValue (divideNat r m) = ratValue r / m := by
  have hd : 0 < denominator r := by simp [denominator]
  have h := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hd.ne' hm.ne'))
  unfold ratValue
  rw [show denominator (divideNat r m) = denominator r * m from h]
  change ((r.1 : ℚ) - r.2.1) / ((denominator r * m : ℕ) : ℚ) =
    (((r.1 : ℚ) - r.2.1) / (denominator r : ℚ)) / m
  rw [Nat.cast_mul, div_div]

theorem divideNat_rec : Primrec₂ divideNat :=
  (fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
    (nat_sub.comp (nat_mul.comp
      (nat_add.comp (snd.comp (snd.comp fst)) (const 1)) snd) (const 1)))

abbrev Counts := ℕ × ℕ × ℕ × ℕ

def denominatorBound (a : Counts) : ℕ :=
  (3 * a.2.1) * (64 * (3 * a.2.2.1 + 16 * a.2.2.2) ^ 2 * 625)

def encodeGap (d : RatCode) (a : Counts) : RatCode :=
  let x := divideNat (minCode d (1, 0, 3)) a.1
  let y := mulCode x x
  divideNat (mulCode y y) (denominatorBound a)

theorem encodeGap_rec : Primrec₂ encodeGap := by
  have hx : Primrec fun z : RatCode × Counts =>
      divideNat (minCode z.1 (1, 0, 3)) z.2.1 :=
    divideNat_rec.comp (minCode_rec.comp fst (const _)) (fst.comp snd)
  have hy := mulCode_rec.comp hx hx
  have hn : Primrec fun a : Counts => 3 * a.2.2.1 + 16 * a.2.2.2 :=
    nat_add.comp (nat_mul.comp (const 3) (fst.comp (snd.comp snd)))
      (nat_mul.comp (const 16) (snd.comp (snd.comp snd)))
  have hsq : Primrec fun a : Counts => (3 * a.2.2.1 + 16 * a.2.2.2) ^ 2 := by
    rw [show (fun a : Counts => (3 * a.2.2.1 + 16 * a.2.2.2) ^ 2) =
      (fun a : Counts => (3 * a.2.2.1 + 16 * a.2.2.2) * (3 * a.2.2.1 + 16 * a.2.2.2)) from
        funext (fun _ => pow_two _)]
    exact nat_mul.comp hn hn
  have hk : Primrec denominatorBound :=
    nat_mul.comp (nat_mul.comp (const 3) (fst.comp snd))
      (nat_mul.comp (nat_mul.comp (const 64) hsq) (const 625))
  exact divideNat_rec.comp (mulCode_rec.comp hy hy) (hk.comp snd)

theorem encodeGap_value (d : RatCode) (a : Counts) (hD : 0 < a.1)
    (hR : 0 < a.2.1) (hV : 0 < a.2.2.1) :
    ratValue (encodeGap d a) =
      rationalGap ((3 * a.2.1 : ℚ)⁻¹) (min (ratValue d) (1 / 4) / a.1)
        (3 * a.2.2.1 + a.2.2.2 * 4 ^ 2) 4 := by
  have hn : 0 < denominatorBound a := by unfold denominatorBound; positivity
  have hquarter : ratValue ((1, 0, 3) : RatCode) = 1 / 4 := by norm_num [ratValue, denominator]
  simp only [encodeGap, divideNat_value _ hn, ratValue_mul, divideNat_value _ hD,
    minCode_spec, hquarter]
  unfold rationalGap denominatorBound
  push_cast
  simp only [div_eq_mul_inv, mul_inv, mul_pow]
  ring

end Papers.LowTotalDegree.BCSHalting.BaseGapRationalCode
