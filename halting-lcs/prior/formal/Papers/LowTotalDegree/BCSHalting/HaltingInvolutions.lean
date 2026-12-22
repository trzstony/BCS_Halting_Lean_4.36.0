module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.Group.Action.End
import Mathlib.Tactic

/-! Elementary finite permutation witnesses used to express group relators
by conjugations of involutions in the base-game compiler. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingInvolutions

open Equiv Equiv.Perm

variable {A : Type}

/-- Choose one fixed representative per permutation cycle. -/
def anchor (p : Perm A) (x : A) : A :=
  (Quotient.mk (SameCycle.setoid p) x).out

theorem anchor_spec (p : Perm A) (x : A) : p.SameCycle (anchor p x) x :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid p) x))

private theorem anchor_eq (p : Perm A) {x y : A} (h : p.SameCycle x y) :
    anchor p x = anchor p y :=
  congrArg Quotient.out (Quotient.sound h)

/-- An exponent taking the chosen cycle representative to the supplied point. -/
def exponent (p : Perm A) (x : A) : ℤ := (anchor_spec p x).choose

private theorem exponent_spec (p : Perm A) (x : A) :
    (p ^ exponent p x) (anchor p x) = x :=
  (anchor_spec p x).choose_spec

/-- Reflection around a chosen anchor of each cycle, including singleton cycles. -/
def reverse (p : Perm A) (x : A) : A := (p ^ (-exponent p x)) (anchor p x)

private theorem exponent_neg_eq (p : Perm A) (a : A) (k l : ℤ)
    (he : (p ^ k) a = (p ^ l) a) : (p ^ (-k)) a = (p ^ (-l)) a := by
  have hh := congrArg (p ^ (-k - l) : Perm A) he
  simp only [← Perm.mul_apply, ← zpow_add] at hh
  rw [show -k - l + k = -l by omega, show -k - l + l = -k by omega] at hh
  exact hh.symm

private theorem reverse_of_anchor (p : Perm A) (x : A) (k : ℤ)
    (h : (p ^ k) (anchor p x) = x) : reverse p x = (p ^ (-k)) (anchor p x) :=
  exponent_neg_eq p _ _ _ ((exponent_spec p x).trans h.symm)

theorem reverse_involutive (p : Perm A) : Function.Involutive (reverse p) := by
  intro x
  have hrel : p.SameCycle (anchor p x) (reverse p x) := ⟨-exponent p x, rfl⟩
  have ha : anchor p (reverse p x) = anchor p x :=
    anchor_eq p ((anchor_spec p x).symm.trans hrel).symm
  have hpow : (p ^ (-exponent p x)) (anchor p (reverse p x)) = reverse p x := by
    rw [ha]
    rfl
  rw [reverse_of_anchor p _ _ hpow, ha, neg_neg, exponent_spec]

theorem reverse_step (p : Perm A) (x : A) : reverse p (p x) = p⁻¹ (reverse p x) := by
  have ha : anchor p (p x) = anchor p x := anchor_eq p (SameCycle.rfl.apply_right).symm
  have hpow : (p ^ (1 + exponent p x)) (anchor p (p x)) = p x := by
    rw [ha, zpow_add, Perm.mul_apply, exponent_spec, zpow_one]
  rw [reverse_of_anchor p _ _ hpow, ha]
  change (p ^ (-(1 + exponent p x))) (anchor p x) = p⁻¹ ((p ^ (-exponent p x)) (anchor p x))
  rw [← Perm.mul_apply, ← zpow_neg_one, ← zpow_add]
  congr 2
  omega

/-- The permutation reversing the order in every cycle. -/
def reversePerm (p : Perm A) : Perm A :=
  ⟨reverse p, reverse p, reverse_involutive p, reverse_involutive p⟩

theorem reversePerm_square (p : Perm A) : reversePerm p * reversePerm p = 1 :=
  Equiv.ext (reverse_involutive p)

theorem reversePerm_mul (p : Perm A) : reversePerm p * p = p⁻¹ * reversePerm p :=
  Equiv.ext (reverse_step p)

/-- Finite permutations admit the cycle-reversal factorization used in the
compiler. The argument in fact works even on infinite cycles. -/
theorem two_involutions (p : Perm A) :
    ∃ u v : Perm A, u * u = 1 ∧ v * v = 1 ∧ u * v = p := by
  refine ⟨reversePerm p, reversePerm p * p, reversePerm_square p, ?_, ?_⟩
  · calc
      _ = (reversePerm p * p) * reversePerm p * p := by simp only [mul_assoc]
      _ = (p⁻¹ * (reversePerm p * reversePerm p)) * p := by
        rw [reversePerm_mul]
        simp only [mul_assoc]
      _ = _ := by rw [reversePerm_square, mul_one, inv_mul_cancel]
  · rw [← mul_assoc, reversePerm_square, one_mul]

section TwoRegisters

variable {Q : Type} [Group Q]

/-- Left translation on the first register. -/
def leftFirst (g : Q) : Perm (Q × Q) :=
  Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl Q)

/-- Left translation on the second register. -/
def leftSecond (g : Q) : Perm (Q × Q) :=
  Equiv.prodCongr (Equiv.refl Q) (Equiv.mulLeft g)

def flipRegisters : Perm (Q × Q) := Equiv.prodComm Q Q

/-- The nontrivial permutation used in the witness for the extended presentation. -/
def twist : Perm (Q × Q) where
  toFun x := (x.1, x.1 * x.2)
  invFun x := (x.1, x.1⁻¹ * x.2)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

theorem leftFirst_leftSecond_commute (g h : Q) : Commute (leftFirst g) (leftSecond h) :=
  Equiv.ext fun _ => rfl

omit [Group Q] in
theorem flipRegisters_square : flipRegisters (Q := Q) * flipRegisters = 1 :=
  Equiv.ext fun _ => rfl

theorem flipRegisters_conj (g : Q) :
    flipRegisters * leftFirst g * flipRegisters = leftSecond g :=
  Equiv.ext fun _ => rfl

theorem twist_conj (g : Q) :
    twist * leftFirst g * twist⁻¹ = leftFirst g * leftSecond g := by
  apply Equiv.ext
  intro x
  change (g * x.1, (g * x.1) * (x.1⁻¹ * x.2)) = (g * x.1, g * x.2)
  simp [mul_assoc]

end TwoRegisters

section Marker

variable {Q : Type} [Group Q] [DecidableEq Q]

/-- Toggle the private Boolean bit at one group coordinate. -/
def flipAt (q : Q) : Perm (Bool × Q) where
  toFun x := (if x.2 = q then !x.1 else x.1, x.2)
  invFun x := (if x.2 = q then !x.1 else x.1, x.2)
  left_inv := by rintro ⟨b, x⟩; by_cases h : x = q <;> simp [h]
  right_inv := by rintro ⟨b, x⟩; by_cases h : x = q <;> simp [h]

def markerTranslate (g : Q) : Perm (Bool × Q) :=
  Equiv.prodCongr (Equiv.refl Bool) (Equiv.mulLeft g)

omit [Group Q] in
theorem flipAt_square (q : Q) : flipAt q * flipAt q = 1 :=
  Equiv.ext fun x => (flipAt q).left_inv x

omit [Group Q] in
theorem flipAt_commute (q r : Q) : Commute (flipAt q) (flipAt r) := by
  apply Equiv.ext
  intro x
  change (if x.2 = q then !(if x.2 = r then !x.1 else x.1)
      else if x.2 = r then !x.1 else x.1, x.2) =
    (if x.2 = r then !(if x.2 = q then !x.1 else x.1)
      else if x.2 = q then !x.1 else x.1, x.2)
  split_ifs <;> simp

theorem markerTranslate_conj (g q : Q) :
    markerTranslate g * flipAt q * (markerTranslate g)⁻¹ = flipAt (g * q) := by
  apply Equiv.ext
  intro x
  change (if g⁻¹ * x.2 = q then !x.1 else x.1, g * (g⁻¹ * x.2)) =
    (if x.2 = g * q then !x.1 else x.1, x.2)
  simp [inv_mul_eq_iff_eq_mul, ← mul_assoc]

/-- The word commutator is a nonidentity involution when the original word
survives. This is the marker in Step 1, realized by the two-register action
of the finite group of Boolean flips and translations. -/
theorem marked_commutator (g : Q) (hg : g ≠ 1) :
    let j := markerTranslate g * flipAt 1 * (markerTranslate g)⁻¹ * (flipAt 1)⁻¹
    j * j = 1 ∧ j ≠ 1 := by
  have hInv : (flipAt (1 : Q))⁻¹ = flipAt 1 := by
    exact inv_eq_of_mul_eq_one_right (flipAt_square 1)
  dsimp only
  rw [hInv, markerTranslate_conj, mul_one]
  constructor
  · rw [(flipAt_commute (1 : Q) g).mul_mul_mul_comm, flipAt_square, flipAt_square, one_mul]
  · intro hh
    have hh' := congrArg (fun p : Perm (Bool × Q) => (p (false, 1)).1) hh
    simp [flipAt, hg.symm] at hh'

end Marker

end Papers.LowTotalDegree.BCSHalting.HaltingInvolutions
