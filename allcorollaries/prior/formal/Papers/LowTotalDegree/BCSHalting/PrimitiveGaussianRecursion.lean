module

public import Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianCodes

/-! Primitive-recursion proofs for the exact natural coefficient code. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianRecursion

open PrimitiveGaussianCodes
open Primrec

theorem denominator_rec : Primrec denominator := succ.comp (snd.comp snd)

theorem negCode_rec : Primrec negCode := (fst.comp snd).pair (fst.pair (snd.comp snd))

theorem addCode_rec : Primrec₂ addCode := by
  have d₁ : Primrec (fun x : RatCode × RatCode => denominator x.1) := denominator_rec.comp fst
  have d₂ : Primrec (fun x : RatCode × RatCode => denominator x.2) := denominator_rec.comp snd
  have p₁ : Primrec (fun x : RatCode × RatCode => x.1.1) := fst.comp fst
  have p₂ : Primrec (fun x : RatCode × RatCode => x.2.1) := fst.comp snd
  have n₁ : Primrec (fun x : RatCode × RatCode => x.1.2.1) := fst.comp (snd.comp fst)
  have n₂ : Primrec (fun x : RatCode × RatCode => x.2.2.1) := fst.comp (snd.comp snd)
  exact (nat_add.comp (nat_mul.comp p₁ d₂) (nat_mul.comp p₂ d₁)).pair <|
    (nat_add.comp (nat_mul.comp n₁ d₂) (nat_mul.comp n₂ d₁)).pair <|
      nat_sub.comp (nat_mul.comp d₁ d₂) (const 1)

theorem mulCode_rec : Primrec₂ mulCode := by
  have d₁ : Primrec (fun x : RatCode × RatCode => denominator x.1) := denominator_rec.comp fst
  have d₂ : Primrec (fun x : RatCode × RatCode => denominator x.2) := denominator_rec.comp snd
  have p₁ : Primrec (fun x : RatCode × RatCode => x.1.1) := fst.comp fst
  have p₂ : Primrec (fun x : RatCode × RatCode => x.2.1) := fst.comp snd
  have n₁ : Primrec (fun x : RatCode × RatCode => x.1.2.1) := fst.comp (snd.comp fst)
  have n₂ : Primrec (fun x : RatCode × RatCode => x.2.2.1) := fst.comp (snd.comp snd)
  exact (nat_add.comp (nat_mul.comp p₁ p₂) (nat_mul.comp n₁ n₂)).pair <|
    (nat_add.comp (nat_mul.comp p₁ n₂) (nat_mul.comp n₁ p₂)).pair <|
      nat_sub.comp (nat_mul.comp d₁ d₂) (const 1)

theorem ratZero_rec : Primrec ratZero := (Primrec.eq.comp fst (fst.comp snd)).decide

theorem ratNonneg_rec : Primrec ratNonneg := (nat_le.comp (fst.comp snd) fst).decide

theorem scale_rec : Primrec₂ scale :=
  (mulCode_rec.comp fst (fst.comp snd)).pair (mulCode_rec.comp fst (snd.comp snd))

theorem add_rec : Primrec₂ PrimitiveGaussianCodes.add :=
  (addCode_rec.comp (fst.comp fst) (fst.comp snd)).pair
    (addCode_rec.comp (snd.comp fst) (snd.comp snd))

theorem neg_rec : Primrec PrimitiveGaussianCodes.neg :=
  (negCode_rec.comp fst).pair (negCode_rec.comp snd)

theorem conj_rec : Primrec conj := fst.pair (negCode_rec.comp snd)

theorem mul_rec : Primrec₂ mul := by
  have p₁ : Primrec (fun x : Code × Code => x.1.1) := fst.comp fst
  have p₂ : Primrec (fun x : Code × Code => x.2.1) := fst.comp snd
  have n₁ : Primrec (fun x : Code × Code => x.1.2) := snd.comp fst
  have n₂ : Primrec (fun x : Code × Code => x.2.2) := snd.comp snd
  exact (addCode_rec.comp (mulCode_rec.comp p₁ p₂)
    (negCode_rec.comp (mulCode_rec.comp n₁ n₂))).pair
    (addCode_rec.comp (mulCode_rec.comp p₁ n₂) (mulCode_rec.comp n₁ p₂))

theorem isZero_rec : Primrec isZero :=
  Primrec.and.comp (ratZero_rec.comp fst) (ratZero_rec.comp snd)

end Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianRecursion
