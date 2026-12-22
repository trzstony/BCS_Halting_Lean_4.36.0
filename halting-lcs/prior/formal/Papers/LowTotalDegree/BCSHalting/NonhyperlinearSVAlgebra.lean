module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic

/-! The exact polynomial identities behind the Slofstra–Vidick converse.
No spectral rounding is needed: the difference I−J implements the
negative sector algebraically, even for arbitrary unitary representatives. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVAlgebra

variable {R : Type} [Ring R]

def bit (X : R) (a : Bool) : R := if a then 1 - X else 1 + X

def parity (a : Bool × Bool × Bool) : Bool := (a.1 ^^ a.2.1) ^^ a.2.2

def rowOp (X : Fin 3 → R) (a : Bool × Bool × Bool) : R :=
  bit (X 0) a.1 * (bit (X 1) a.2.1 * bit (X 2) a.2.2)

def slotBit (a : Bool × Bool × Bool) (i : Fin 3) : Bool :=
  if i = 0 then a.1 else if i = 1 then a.2.1 else a.2.2

def signed (a : Bool) (A : R) : R := if a then -A else A

theorem bit_commute_left {X Y : R} (h : Commute X Y) (a : Bool) : Commute (bit X a) Y := by
  cases a
  · exact (Commute.one_left Y).add_left h
  · exact (Commute.one_left Y).sub_left h

theorem bit_commute {X Y : R} (h : Commute X Y) (a b : Bool) :
    Commute (bit X a) (bit Y b) :=
  (bit_commute_left (bit_commute_left h a).symm b).symm

theorem signed_mul (a : Bool) (A B : R) :
    signed a A * B = signed a (A * B) := by cases a <;> simp [signed]

theorem mul_signed (a : Bool) (A B : R) :
    A * signed a B = signed a (A * B) := by cases a <;> simp [signed]

theorem signed_signed (a b : Bool) (A : R) :
    signed a (signed b A) = signed (a ^^ b) A := by cases a <;> cases b <;> simp [signed]

theorem bit_eigen (X : R) (hSq : X * X = 1) (a : Bool) :
    X * bit X a = signed a (bit X a) := by
  cases a
  · change X * (1 + X) = 1 + X
    rw [mul_add, mul_one, hSq, add_comm X]
  · change X * (1 - X) = -(1 - X)
    rw [mul_sub, mul_one, hSq, neg_sub]

theorem row_commute {X : Fin 3 → R} {z : R} (h : ∀ i, Commute (X i) z)
    (a : Bool × Bool × Bool) : Commute (rowOp X a) z :=
  (bit_commute_left (h 0) _).mul_left
    ((bit_commute_left (h 1) _).mul_left (bit_commute_left (h 2) _))

theorem slot_eigen (X : Fin 3 → R) (hSq : ∀ i, X i * X i = 1)
    (hCom : ∀ i j, Commute (X i) (X j)) (a : Bool × Bool × Bool) (i : Fin 3) :
    X i * rowOp X a = signed (slotBit a i) (rowOp X a) := by
  have h₁ := (bit_commute_left (hCom 0 1) a.1).symm
  have h₂ := (bit_commute_left (hCom 0 2) a.1).symm
  have h₃ := (bit_commute_left (hCom 1 2) a.2.1).symm
  fin_cases i
  · change X 0 * rowOp X a = signed a.1 (rowOp X a)
    rw [rowOp, ← mul_assoc, bit_eigen _ (hSq 0), signed_mul]
  · change X 1 * rowOp X a = signed a.2.1 (rowOp X a)
    rw [rowOp, ← mul_assoc, h₁.eq, mul_assoc,
      ← mul_assoc (X 1), bit_eigen _ (hSq 1), signed_mul, mul_signed]
  · change X 2 * rowOp X a = signed a.2.2 (rowOp X a)
    rw [rowOp, ← mul_assoc, h₂.eq, mul_assoc,
      ← mul_assoc (X 2), h₃.eq, mul_assoc (bit (X 1) a.2.1),
      bit_eigen _ (hSq 2), mul_signed, mul_signed]

theorem row_parity_eigen (X : Fin 3 → R) (hSq : ∀ i, X i * X i = 1)
    (hCom : ∀ i j, Commute (X i) (X j)) (a : Bool × Bool × Bool) :
    (X 0 * (X 1 * X 2)) * rowOp X a = signed (parity a) (rowOp X a) := by
  rw [mul_assoc, mul_assoc (X 1), slot_eigen X hSq hCom a 2, mul_signed,
    slot_eigen X hSq hCom a 1, mul_signed, mul_signed, slot_eigen X hSq hCom a 0]
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [slotBit, parity, signed]

theorem slot_mismatch (X : Fin 3 → R) (hSq : ∀ i, X i * X i = 1)
    (hCom : ∀ i j, Commute (X i) (X j)) (a : Bool × Bool × Bool) (i : Fin 3) (b : Bool)
    (hb : slotBit a i ≠ b) : rowOp X a * bit (X i) b = 0 := by
  have h := slot_eigen X hSq hCom a i
  rw [← (row_commute (fun j => hCom j i) a).eq] at h
  cases ha : slotBit a i <;> cases b
  · exact (hb ha).elim
  · change rowOp X a * (1 - X i) = 0
    rw [ha] at h
    change rowOp X a * X i = rowOp X a at h
    rw [mul_sub, mul_one, h, sub_self]
  · change rowOp X a * (1 + X i) = 0
    rw [ha] at h
    change rowOp X a * X i = -rowOp X a at h
    rw [mul_add, mul_one, h, add_neg_cancel]
  · exact (hb ha).elim

theorem marked_mismatch (X : Fin 3 → R) (J : R)
    (hJ : ∀ i, Commute J (X i)) (hSq : ∀ i, X i * X i = 1)
    (hCom : ∀ i j, Commute (X i) (X j)) (a : Bool × Bool × Bool) (i : Fin 3) (b : Bool)
    (hb : slotBit a i ≠ b) : rowOp X a * (1 - J) * bit (X i) b = 0 := by
  have hc : Commute (1 - J) (bit (X i) b) :=
    (bit_commute_left ((Commute.one_left (X i)).sub_left (hJ i)).symm b).symm
  rw [mul_assoc, hc.eq, ← mul_assoc, slot_mismatch X hSq hCom a i b hb, zero_mul]

theorem marked_parity {S : Type} [Field S] [CharZero S] [Algebra S R]
    (X : Fin 3 → R) (J : R) (hJ : J * J = 1)
    (hSq : ∀ i, X i * X i = 1) (hCom : ∀ i j, Commute (X i) (X j))
    (b : Bool) (hp : X 0 * (X 1 * X 2) = if b then J else 1)
    (a : Bool × Bool × Bool) (ha : parity a ≠ b) :
    rowOp X a * (1 - J) = 0 := by
  let C := X 0 * (X 1 * X 2)
  let A := rowOp X a
  let D := 1 - J
  have hCD : C * D = signed b D := by
    change (X 0 * (X 1 * X 2)) * (1 - J) = signed b (1 - J)
    rw [hp]
    cases b
    · exact one_mul _
    · change J * (1 - J) = -(1 - J)
      rw [mul_sub, mul_one, hJ, neg_sub]
  have hc : Commute A C :=
    (row_commute (fun i => hCom i 0) a).mul_right
      ((row_commute (fun i => hCom i 1) a).mul_right (row_commute (fun i => hCom i 2) a))
  have he : signed (parity a) (A * D) = signed b (A * D) := calc
    _ = signed (parity a) A * D := (signed_mul _ _ _).symm
    _ = (C * A) * D := by rw [row_parity_eigen X hSq hCom a]
    _ = A * (C * D) := by rw [← hc.eq, mul_assoc]
    _ = _ := by rw [hCD, mul_signed]
  have hn : (2 : S) ≠ 0 := by norm_num
  cases ht : parity a <;> cases b
  · exact (ha ht).elim
  · rw [ht] at he
    change A * D = -(A * D) at he
    exact (smul_eq_zero.mp (show (2 : S) • (A * D) = 0 by
      rw [two_smul]
      nth_rw 2 [he]
      exact add_neg_cancel _)).resolve_left hn
  · rw [ht] at he
    change -(A * D) = A * D at he
    exact (smul_eq_zero.mp (show (2 : S) • (A * D) = 0 by
      rw [two_smul]
      nth_rw 1 [← he]
      exact neg_add_cancel _)).resolve_left hn
  · exact (ha ht).elim

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVAlgebra
