import NativeGridLiteralWire
import NativeGridWeightCode
import Papers.LowTotalDegree.BCSHalting.SampledComparisonGame

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace HaltingLCS.NativeGridFeasibility.LiteralWire

open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes
open QuantumParallelRepetition SampledComparisonGame
open ComparisonOperatorCauchy
open scoped BigOperators

def atSlot (r : Row) (s : Fin 3) : ℕ :=
  if s = 0 then r.1 else if s = 1 then r.2.1 else r.2.2.1

theorem atSlot_le_maxRow (r : Row) (s : Fin 3) : atSlot r s ≤ maxRow r := by
  fin_cases s <;> simp [atSlot, maxRow] <;> omega

def sendNumeric (l : List Row) (v : Fin 3 × Fin l.length) : Fin (bound l) :=
  ⟨atSlot (l.get v.2) v.1, (atSlot_le_maxRow _ _).trans_lt
    (bound_row (List.get_mem _ _))⟩

theorem getRow_fin (l : List Row) (i : Fin l.length) : getRow l i = l.get i := by
  simp [getRow, List.getD_eq_getElem?_getD, getElem?_pos l i.val i.isLt]

def slotFin (r : Row) (y : ℕ) : Fin 3 :=
  ⟨slot r y, by
    unfold slot
    by_cases h : r.1 = y <;> by_cases h' : r.2.1 = y <;> simp [h,h']⟩

noncomputable def mass (l : List Row) : ℝ := (3 * (l.length : ℝ))⁻¹

theorem mass_total (l : List Row) (h : 0 < l.length) :
    (∑ _ : Fin 3 × Fin l.length, mass l) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  unfold mass
  norm_num
  field_simp

noncomputable def rawGame (l : List Row) (h : 0 < l.length) :
    Game (Fin l.length) (Fin (bound l)) Answer Bool :=
  SampledComparisonGame.game (fun _ => mass l) (fun _ => by unfold mass; positivity)
    (mass_total l h) Prod.snd (sendNumeric l) (fun x => (l.get x).2.2.2)
    (fun x y => slotFin (l.get x) y)

def answerEquiv : Fin 8 ≃ Answer where
  toFun i := ans i
  invFun a := ⟨a.1.toNat + 2*a.2.1.toNat + 4*a.2.2.toNat, by
    rcases a with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> decide⟩
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by rintro ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> decide

def boolEquiv : Fin 2 ≃ Bool where
  toFun i := bit i 0
  invFun b := ⟨b.toNat, by cases b <;> decide⟩
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro b; cases b <;> decide

theorem bit_at_slot (a : ℕ) (s : Fin 3) :
    responseAtSlot (ans a) s = bit a s := by
  fin_cases s <;> rfl

noncomputable def numericGame (l : List Row) (h : 0 < l.length) :
    Game (Fin l.length) (Fin (bound l)) (Fin 8) (Fin 2) where
  questionWeight := (rawGame l h).questionWeight
  weight_nonneg := (rawGame l h).weight_nonneg
  weight_normalized := (rawGame l h).weight_normalized
  predicate x y a b := (rawGame l h).predicate x y (answerEquiv a) (boolEquiv b)

theorem predicate_eq (l : List Row) (h : 0 < l.length)
    (p q : ℕ) (x : Fin l.length) (y : Fin (bound l)) (a : Fin 8) (b : Fin 2) :
    (numericGame l h).predicate x y a b = payoff (l,p,q) (x,y,a,b) := by
  change decide (parity3 (ans a) = (l.get x).2.2.2 ∧
    responseAtSlot (ans a) (slotFin (l.get x) y) = bit b 0) = _
  rw [bit_at_slot]
  simp only [payoff, getRow_fin, ans, parity3, slotFin]
  by_cases h1 : Bool.xor (Bool.xor (bit a 0) (bit a 1)) (bit a 2) = (l.get x).2.2.2 <;>
    by_cases h2 : bit a (slot (l.get x) y) = bit b 0 <;> simp [h1,h2]

theorem weight_eq (l : List Row) (h : 0 < l.length) (p q : ℕ)
    (x : Fin l.length) (y : Fin (bound l)) :
    (ratValue (weight (l,p,q) (x,y)) : ℝ) = (numericGame l h).questionWeight x y := by
  classical
  have hm : (3 * l.length - 1 + 1 : ℕ) = 3 * l.length := by omega
  simp only [weight, getRow_fin, ratValue, denominator, hm, Nat.cast_zero, sub_zero,
    Rat.cast_div, Rat.cast_natCast, Nat.cast_mul]
  simp only [numericGame, rawGame, SampledComparisonGame.game, pushedWeight]
  rw [Fintype.sum_prod_type]
  simp only [ite_and]
  simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_three]
  simp only [Fin.ext_iff]
  simp [mass, countAt, indicator, sendNumeric, atSlot]
  by_cases h0 : l[x.val].1 = (y : ℕ) <;>
    by_cases h1 : l[x.val].2.1 = (y : ℕ) <;>
    by_cases h2 : l[x.val].2.2.1 = (y : ℕ) <;>
    simp [h0,h1,h2] <;> ring


theorem canonical_value (p : List Row × ℕ × ℕ) (xy : ℕ × ℕ) :
    ratValue (weightCanonical p xy) = ratValue (weight p xy) := by
  unfold weightCanonical
  split
  · rename_i h
    simp [weight, ratValue, zeroCode, h, denominator]
  · rfl

theorem weightCanonical_is_canonical (l : List Row) (p q : ℕ) (x : Fin l.length)
    (y : ℕ) (h01 : (l.get x).1 ≠ (l.get x).2.1)
    (h02 : (l.get x).1 ≠ (l.get x).2.2.1)
    (h12 : (l.get x).2.1 ≠ (l.get x).2.2.1) :
    ofRat (ratValue (weightCanonical (l,p,q) (x,y))) =
      weightCanonical (l,p,q) (x,y) := by
  have h := countAt_le_one (l.get x) y h01 h02 h12
  have h01' : countAt (l.get x) y = 0 ∨ countAt (l.get x) y = 1 := by omega
  rcases h01' with he | he
  · rw [weightCanonical, getRow_fin, he, ite_eq_left rfl]
    exact canon_zeroCode
  · rw [weightCanonical, getRow_fin, he, ite_eq_right (by omega), weight, getRow_fin, he]
    exact canon_yield_one _

end HaltingLCS.NativeGridFeasibility.LiteralWire

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.predicate_eq
#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.weight_eq
