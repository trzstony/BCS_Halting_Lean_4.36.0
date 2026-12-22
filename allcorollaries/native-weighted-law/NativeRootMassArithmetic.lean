import NativeLiteralFiveTemplates

set_option maxHeartbeats 460000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency true

/-! Native exact rational arithmetic for the per-root Section 3 laws.
Five fixed branch fractions suffice; no common-denominator chain over the
growing occurrence array is necessary. No rational reduction is needed. -/

namespace HaltingLCS.NativeRootMassArithmetic

open Turing.MultiTapeTM ComputableInPolyTime

abbrev Fraction := ℕ × ℕ
abbrev Five := Fraction × Fraction × Fraction × Fraction × Fraction

def encFrac : Fraction ↪ List Bool := encPair encNat encNat
def encFive : Five ↪ List Bool :=
  encPair encFrac (encPair encFrac (encPair encFrac (encPair encFrac encFrac)))

def value (c : Fraction) : ℚ := (c.1 : ℚ) / c.2

def add (a b : Fraction) : Fraction := (a.1*b.2 + b.1*a.2, a.2*b.2)

theorem add_polytime : ComputableInPolyTime (fun p : Fraction × Fraction => add p.1 p.2)
    (encPair encFrac encFrac) encFrac := by
  let a := fst encFrac encFrac
  let b := snd encFrac encFrac
  have h₁ := binary_mul' a.fst' b.snd'
  have h₂ := binary_mul' b.fst' a.snd'
  have hd := binary_mul' a.snd' b.snd'
  exact (binary_add' h₁ h₂).prod hd

theorem add_pos {a b : Fraction} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (add a b).2 := Nat.mul_pos ha hb

theorem add_exact {a b : Fraction} (ha : 0 < a.2) (hb : 0 < b.2) :
    value (add a b) = value a + value b := by
  have ha' : (a.2 : ℚ) ≠ 0 := by positivity
  have hb' : (b.2 : ℚ) ≠ 0 := by positivity
  simp only [value, add, Nat.cast_add, Nat.cast_mul]
  field_simp <;> ring

def fiveSum (p : Five) : Fraction :=
  add (add (add (add p.1 p.2.1) p.2.2.1) p.2.2.2.1) p.2.2.2.2

attribute [local irreducible] add

theorem fiveSum_polytime : ComputableInPolyTime fiveSum encFive encFrac := by
  let e₁ := encPair encFrac encFrac
  let e₂ := encPair encFrac e₁
  let e₃ := encPair encFrac e₂
  have a := fst encFrac e₃
  have b := snd encFrac e₃
  have h₁ := add_polytime.comp (a.prod b.fst')
  have h₂ := add_polytime.comp (h₁.prod b.snd'.fst')
  have h₃ := add_polytime.comp (h₂.prod b.snd'.snd'.fst')
  have h₄ := add_polytime.comp (h₃.prod b.snd'.snd'.snd')
  exact h₄

theorem fiveSum_exact (p : Five)
    (h₁ : 0 < p.1.2) (h₂ : 0 < p.2.1.2) (h₃ : 0 < p.2.2.1.2)
    (h₄ : 0 < p.2.2.2.1.2) (h₅ : 0 < p.2.2.2.2.2) :
    value (fiveSum p) =
      value p.1 + value p.2.1 + value p.2.2.1 + value p.2.2.2.1 + value p.2.2.2.2 := by
  have h₁₂ := add_pos h₁ h₂
  have h₁₂₃ := add_pos h₁₂ h₃
  have h₁₂₃₄ := add_pos h₁₂₃ h₄
  rw [fiveSum, add_exact h₁₂₃₄ h₅, add_exact h₁₂₃ h₄, add_exact h₁₂ h₃, add_exact h₁ h₂]

abbrev MixInput := ℕ × ℕ × ℕ × Bool
def encMix : MixInput ↪ List Bool := encPair encNat (encPair encNat (encPair encNat encBool))

/-- coefficient numerator, sum of pair numerators, adjoined count, adjoined flag. -/
def mix (p : MixInput) : Fraction :=
  (p.1*p.2.2.1 + p.2.2.2.toNat*p.2.1, (2*p.2.1)*p.2.2.1)

theorem mix_polytime : ComputableInPolyTime mix encMix encFrac := by
  have a := fst encNat (encPair encNat (encPair encNat encBool))
  have rem := snd encNat (encPair encNat (encPair encNat encBool))
  have t := rem.fst'
  have c := rem.snd'.fst'
  have u : ComputableInPolyTime (fun s : Bool => s.toNat) encBool encNat :=
    of_finite Bool.toNat
  have b := u.comp rem.snd'.snd'
  have h₁ := binary_mul' a c
  have h₂ := binary_mul' b t
  have hd := binary_mul' (binary_mul' (const 2) t) c
  exact (binary_add' h₁ h₂).prod hd

theorem mix_den_pos (p : MixInput) (hT : 0 < p.2.1) (hA : 0 < p.2.2.1) :
    0 < (mix p).2 :=
  Nat.mul_pos (Nat.mul_pos (by decide) hT) hA

theorem mix_exact (p : MixInput) (hT : 0 < p.2.1) (hA : 0 < p.2.2.1) :
    value (mix p) =
      ((p.1 : ℚ) / p.2.1 + (if p.2.2.2 then 1 / (p.2.2.1 : ℚ) else 0)) / 2 := by
  have ht : (p.2.1 : ℚ) ≠ 0 := by positivity
  have ha : (p.2.2.1 : ℚ) ≠ 0 := by positivity
  have hu : ((p.2.2.2.toNat : ℕ) : ℚ) / p.2.2.1 =
      (if p.2.2.2 then 1 / (p.2.2.1 : ℚ) else 0) := by cases p.2.2.2 <;> simp
  rw [← hu]
  simp only [value, mix, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp <;> ring

end HaltingLCS.NativeRootMassArithmetic

#print axioms HaltingLCS.NativeRootMassArithmetic.fiveSum_polytime
#print axioms HaltingLCS.NativeRootMassArithmetic.fiveSum_exact
#print axioms HaltingLCS.NativeRootMassArithmetic.mix_polytime
#print axioms HaltingLCS.NativeRootMassArithmetic.mix_exact
