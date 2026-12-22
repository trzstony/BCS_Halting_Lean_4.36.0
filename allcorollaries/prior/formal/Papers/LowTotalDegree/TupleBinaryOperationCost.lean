module

public import Papers.LowTotalDegree.TupleBinaryExecutableField
public import Papers.LowTotalDegree.TupleBinarySearchCost
public import Papers.LowTotalDegree.TupleVerifierWireSize
import Mathlib.Tactic

/-! Instrumentation of the concrete coefficient algorithms used by the searched
verifier. The cost unit counts coefficient arithmetic, compared bits, and
explicit conservative charges for enumerated candidate vectors. It is not a
Turing-machine step count or a claim about Lean's compiler. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Polynomial

variable {e : ℕ}

local notation "Bits" => Vector (ZMod 2) e

/-- Charge both recursive enumerations as written, including list concatenation
and copying both tails into their extended vectors. -/
def chargedBinaryTails : (n : ℕ) → List (Vector (ZMod 2) n) × ℕ
  | 0 => ([Vector.ofFn Fin.elim0], 1)
  | n + 1 =>
    let p := chargedBinaryTails n
    ((p.1.map fun v => v.push 0) ++ (p.1.map fun v => v.push 1),
      2 * p.2 + p.1.length * (2 * n + 8))

theorem chargedBinaryTails_exact (n : ℕ) :
    (chargedBinaryTails n).1 = binaryTailVectors n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chargedBinaryTails, binaryTailVectors, ih]

theorem chargedBinaryTails_cost (n : ℕ) :
    (chargedBinaryTails n).2 ≤ 8 * (n + 1)^2 * 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [chargedBinaryTails, chargedBinaryTails_exact, binaryTailVectors_length, pow_succ]
    calc
      _ ≤ 2 * (8 * (n + 1)^2 * 2^n) + 2^n * (2 * n + 8) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 ih) _
      _ = (16 * (n + 1)^2 + (2 * n + 8)) * 2^n := by ring
      _ ≤ (16 * (n + 1 + 1)^2) * 2^n := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring

/-- The actual convolution, with two charged bit operations per summand,
including padded zero coefficients. -/
def chargedResidueConvolution (u v : Bits) : Vector (ZMod 2) (2 * e + 1) × ℕ :=
  (residueConvolution u v, ∑ i : Fin (2 * e + 1), 2 * (Finset.antidiagonal i.val).card)

theorem chargedResidueConvolution_cost (u v : Bits) :
    (chargedResidueConvolution u v).2 ≤ 8 * (e + 1)^2 := by
  unfold chargedResidueConvolution
  change (∑ i : Fin (2 * e + 1), 2 * (Finset.antidiagonal i.val).card) ≤ _
  calc
    _ ≤ ∑ _i : Fin (2 * e + 1), 2 * (2 * e + 1) := by
      apply sum_le_sum
      intro i _
      rw [Finset.Nat.card_antidiagonal]
      exact Nat.mul_le_mul_left _ i.isLt
    _ = (2 * e + 1) * (2 * (2 * e + 1)) := by simp
    _ ≤ _ := by nlinarith

/-- Concrete multiplication calls the materialized convolution and then exactly
the previously checked number of dense reduction steps. -/
def chargedResidueMul (modulus : Vector (ZMod 2) (e + 1)) (u v : Bits) : Bits × ℕ :=
  let a := chargedResidueConvolution u v
  let r := countedRemainderLoop modulus.get (2 * e + 1 - e) (by omega) a.1
  (residueTruncate r.1, a.2 + r.2)

theorem chargedResidueMul_exact (modulus : Vector (ZMod 2) (e + 1)) (u v : Bits) :
    (chargedResidueMul modulus u v).1 = residueMul modulus u v := by
  unfold chargedResidueMul residueMul vectorRemainder
  dsimp only
  rw [(countedRemainderLoop_exact _ _ _ _).1]
  rfl

theorem chargedResidueMul_cost (modulus : Vector (ZMod 2) (e + 1)) (u v : Bits) :
    (chargedResidueMul modulus u v).2 ≤ 12 * (e + 1)^2 := by
  unfold chargedResidueMul
  dsimp only
  rw [(countedRemainderLoop_exact _ _ _ _).2]
  have hp := chargedResidueConvolution_cost u v
  have he : 2 * e + 1 - e = e + 1 := by omega
  rw [he]
  nlinarith

/-- The inversion algorithm uses the same early-stopping search and default
as residueInv. Each equality is charged for all e coefficient bits. -/
def chargedResidueInv (modulus : Vector (ZMod 2) (e + 1)) (u : Bits) : Bits × ℕ :=
  let vs := chargedBinaryTails e
  let p := countedFind (fun v : Bits =>
    let r := chargedResidueMul modulus u v
    (decide (r.1 = residueOne (ZMod 2) e), r.2 + e)) vs.1
  (p.1.getD (residueZero (ZMod 2) e), vs.2 + p.2)

theorem chargedResidueInv_exact (modulus : Vector (ZMod 2) (e + 1)) (u : Bits) :
    (chargedResidueInv modulus u).1 = residueInv modulus u := by
  simp [chargedResidueInv, residueInv, countedFind_exact, chargedBinaryTails_exact,
    chargedResidueMul_exact]

theorem chargedResidueInv_cost (modulus : Vector (ZMod 2) (e + 1)) (u : Bits) :
    (chargedResidueInv modulus u).2 ≤ 21 * (e + 1)^2 * 2^e := by
  unfold chargedResidueInv
  let test (v : Bits) :=
    let r := chargedResidueMul modulus u v
    (decide (r.1 = residueOne (ZMod 2) e), r.2 + e)
  have ht (v : Bits) : (test v).2 ≤ 13 * (e + 1)^2 := by
    have h := chargedResidueMul_cost modulus u v
    change (chargedResidueMul modulus u v).2 + e ≤ _
    nlinarith
  have h (xs : List Bits) : (countedFind test xs).2 ≤ xs.length * (13 * (e + 1)^2) :=
    (countedFind_cost _ _).trans (list_sum_map_le _ _ _ (fun v _ => ht v))
  change (chargedBinaryTails e).2 + (countedFind test (chargedBinaryTails e).1).2 ≤ _
  rw [chargedBinaryTails_exact]
  calc
    _ ≤ 8 * (e + 1)^2 * 2^e + (binaryTailVectors e).length * (13 * (e + 1)^2) :=
      Nat.add_le_add (chargedBinaryTails_cost e) (h _)
    _ = _ := by rw [binaryTailVectors_length]; ring

def chargedResidueDiv (modulus : Vector (ZMod 2) (e + 1)) (u v : Bits) : Bits × ℕ :=
  let a := chargedResidueInv modulus v
  let b := chargedResidueMul modulus u a.1
  (b.1, a.2 + b.2)

theorem chargedResidueDiv_exact (modulus : Vector (ZMod 2) (e + 1)) (u v : Bits) :
    (chargedResidueDiv modulus u v).1 = residueDiv modulus u v := by
  simp [chargedResidueDiv, residueDiv, chargedResidueMul_exact, chargedResidueInv_exact]

theorem chargedResidueDiv_cost (modulus : Vector (ZMod 2) (e + 1)) (u v : Bits) :
    (chargedResidueDiv modulus u v).2 ≤ 33 * (e + 1)^2 * 2^e := by
  unfold chargedResidueDiv
  calc
    _ ≤ 21 * (e + 1)^2 * 2^e + 12 * (e + 1)^2 :=
      Nat.add_le_add (chargedResidueInv_cost _ _) (chargedResidueMul_cost _ _ _)
    _ ≤ 21 * (e + 1)^2 * 2^e + 12 * (e + 1)^2 * 2^e := by
      exact Nat.add_le_add_left
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) _
    _ = _ := by ring

/-- Uniform bound per field expression node. Zero and one are fixed input
vectors, addition charges e bit operations and subtraction at most 2e. -/
def binaryFieldOpCharge (e : ℕ) : ℕ := 33 * (e + 1)^2 * 2^e

/-- Evaluate the field expression in the actual binary coefficient algorithms.
Each arithmetic node is executed once. -/
def chargedFieldExpr (modulus : Vector (ZMod 2) (e + 1)) :
    FieldCheckExpr Bits → Bits × ℕ
  | .input x => (x, 0)
  | .add x y =>
    let a := chargedFieldExpr modulus x
    let b := chargedFieldExpr modulus y
    (residueAdd a.1 b.1, a.2 + b.2 + e)
  | .sub x y =>
    let a := chargedFieldExpr modulus x
    let b := chargedFieldExpr modulus y
    (residueSub a.1 b.1, a.2 + b.2 + 2 * e)
  | .mul x y =>
    let a := chargedFieldExpr modulus x
    let b := chargedFieldExpr modulus y
    let p := chargedResidueMul modulus a.1 b.1
    (p.1, a.2 + b.2 + p.2)
  | .div x y =>
    let a := chargedFieldExpr modulus x
    let b := chargedFieldExpr modulus y
    let p := chargedResidueDiv modulus a.1 b.1
    (p.1, a.2 + b.2 + p.2)

theorem chargedFieldExpr_exact (modulus : Vector (ZMod 2) (e + 1))
    [Fact (Irreducible (polynomialFromWire modulus.get))] (he : 0 < e)
    (hl : modulus.get (Fin.last e) = 1) (hm : (polynomialFromWire modulus.get).Monic)
    (hd : (polynomialFromWire modulus.get).degree = e) (x : FieldCheckExpr Bits) :
    letI := executableBinaryField modulus he hl hm hd
    (chargedFieldExpr modulus x).1 = x.eval := by
  let _ := executableBinaryField modulus he hl hm hd
  induction x with
  | input x => rfl
  | add x y hx hy =>
    change residueAdd (chargedFieldExpr modulus x).1 (chargedFieldExpr modulus y).1 =
      residueAdd x.eval y.eval
    rw [hx, hy]
  | sub x y hx hy =>
    change residueSub (chargedFieldExpr modulus x).1 (chargedFieldExpr modulus y).1 =
      residueSub x.eval y.eval
    rw [hx, hy]
  | mul x y hx hy =>
    change (chargedResidueMul modulus (chargedFieldExpr modulus x).1
      (chargedFieldExpr modulus y).1).1 = residueMul modulus x.eval y.eval
    rw [chargedResidueMul_exact, hx, hy]
  | div x y hx hy =>
    change (chargedResidueDiv modulus (chargedFieldExpr modulus x).1
      (chargedFieldExpr modulus y).1).1 = residueDiv modulus x.eval y.eval
    rw [chargedResidueDiv_exact, hx, hy]

theorem chargedFieldExpr_cost (modulus : Vector (ZMod 2) (e + 1)) (x : FieldCheckExpr Bits) :
    (chargedFieldExpr modulus x).2 ≤ x.cost * binaryFieldOpCharge e := by
  have hsmall : 12 * (e + 1)^2 ≤ binaryFieldOpCharge e := by
    unfold binaryFieldOpCharge
    exact (Nat.mul_le_mul_right _ (by decide : 12 ≤ 33)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have hsub : 2 * e ≤ binaryFieldOpCharge e := (show 2 * e ≤ 12 * (e + 1)^2 by
    nlinarith).trans hsmall
  induction x with
  | input x => simp [chargedFieldExpr, FieldCheckExpr.cost]
  | add x y hx hy =>
    simp only [chargedFieldExpr, FieldCheckExpr.cost, add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add hx hy) (by omega)
  | sub x y hx hy =>
    simp only [chargedFieldExpr, FieldCheckExpr.cost, add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add hx hy) hsub
  | mul x y hx hy =>
    simp only [chargedFieldExpr, FieldCheckExpr.cost, add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add hx hy) ((chargedResidueMul_cost _ _ _).trans hsmall)
  | div x y hx hy =>
    simp only [chargedFieldExpr, FieldCheckExpr.cost, add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add hx hy) (chargedResidueDiv_cost _ _ _)

/-- The manuscript chooses q linear in h, so even exhaustive inversion gives
a polynomial coefficient-operation bound for each charged arithmetic node. -/
theorem chosenFieldOpCharge_cubic {h s : ℕ} (hs : s ≤ h) :
    binaryFieldOpCharge (fieldExponent h s) ≤ 33 * (25600 * (h + 1))^3 := by
  let E := fieldExponent h s
  let Q := 25600 * (h + 1)
  have hq : 2 ^ E ≤ Q := (fieldPower_linear hs).le
  have he : E + 1 ≤ Q := (Nat.succ_le_of_lt E.lt_two_pow_self).trans hq
  change 33 * (E + 1)^2 * 2^E ≤ 33 * Q^3
  calc
    _ ≤ 33 * Q^2 * Q := Nat.mul_le_mul
      (Nat.mul_le_mul_left 33 (Nat.pow_le_pow_left he 2)) hq
    _ = _ := by ring

end Papers.LowTotalDegree.Tuple
