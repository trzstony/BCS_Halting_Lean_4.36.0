module

public import Papers.LowTotalDegree.TupleNativeBinaryFieldMul
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic

/-! The original little-endian enumeration, run using only the field-size
budget already supplied by the public layout. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

theorem residueBoolWord_push {n : ℕ} (v : Vector (ZMod 2) n) (x : ZMod 2) :
    residueBoolWord (v.push x) = residueBoolWord v ++ [nativeFieldBit x] := by
  unfold residueBoolWord nativeFieldBit
  rw [List.ofFn_succ']
  have ht (i : Fin n) : (v.push x).get i.castSucc = v.get i :=
    Vector.getElem_push_lt i.isLt
  have hl : (v.push x).get (Fin.last n) = x := Vector.getElem_push_eq
  simp [ht, hl]

private theorem appendHighBit_flatMap (xs : List (List Bool)) (b : Bool) :
    (xs.flatMap fun w => [false :: w, true :: w]).map (· ++ [b]) =
      (xs.map (· ++ [b])).flatMap fun w => [false :: w, true :: w] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- The least-significant-first machine enumeration puts all words with
last bit zero first, in the same low-bit order. -/
theorem native_enumList_lastBit (n : ℕ) :
    Cslib.BitString.enumList (n + 1) =
      ((Cslib.BitString.enumList n).map (· ++ [false])) ++
        ((Cslib.BitString.enumList n).map (· ++ [true])) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Cslib.BitString.enumList_succ (n + 1)]
    conv_lhs => rw [ih, List.flatMap_append]
    rw [Cslib.BitString.enumList_succ n, appendHighBit_flatMap, appendHighBit_flatMap]

/-- Literal list equality preserves the order in which the counted searches
visit candidates, rather than just proving an equality of candidate sets. -/
theorem native_enumList_eq_counted (n : ℕ) :
    Cslib.BitString.enumList n = (chargedBinaryTails n).1.map residueBoolWord := by
  simp only [chargedBinaryTails_exact]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [native_enumList_lastBit, ih]
    simp [binaryTailVectors, Function.comp_def, residueBoolWord_push, nativeFieldBit]

/-- The public field-size bound is linear in the unary layout parameter. -/
def nativeLayoutFieldBudget (h : ℕ) : ℕ := 25600 * (h + 1)

theorem nativeLayoutFieldBudget_fieldExponent {h s : ℕ} (hs : s ≤ h) :
    2 ^ fieldExponent h s ≤ nativeLayoutFieldBudget h :=
  (fieldPower_linear hs).le

/-- On malformed layouts clamp the request, so native polynomial time holds
for every encoded input and not just for the actual verifier's layouts. -/
def nativeBoundedWidth (p : ℕ × ℕ) : ℕ :=
  min p.2 (Nat.log 2 (nativeLayoutFieldBudget p.1))

def nativeEnumerationEncoding : (ℕ × ℕ) ↪ List Bool := encPair encUnary encUnary

private theorem nativeUnaryLogTwo_polytime :
    ComputableInPolyTime (Nat.log 2) encUnary encUnary := by
  have hn : ComputableInPolyTime (fun n : ℕ => n.size - 1) encUnary encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.binary_size.comp ComputableInPolyTime.unary_to_binary)
      (ComputableInPolyTime.const 1)
  refine hn.of_enc_eq fun n => ?_
  rw [← Nat.log2_eq_size_sub_one, Nat.log2_eq_log_two]

theorem nativeBoundedWidth_polytime :
    ComputableInPolyTime nativeBoundedWidth nativeEnumerationEncoding encUnary := by
  let enc := encPair encUnary encUnary
  have hcap : ComputableInPolyTime (fun p : ℕ × ℕ => nativeLayoutFieldBudget p.1)
      enc encUnary := by
    unfold nativeLayoutFieldBudget enc
    fun_prop
  have hlog : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.log 2 (nativeLayoutFieldBudget p.1))
      enc encUnary := nativeUnaryLogTwo_polytime.comp hcap
  have hp : ComputableInPolyTime (fun p : ℕ × ℕ =>
      (p.2, Nat.log 2 (nativeLayoutFieldBudget p.1))) enc (encPair encUnary encUnary) :=
    (ComputableInPolyTime.snd encUnary encUnary).prod hlog
  change ComputableInPolyTime (fun p : ℕ × ℕ => min p.2 (Nat.log 2 (nativeLayoutFieldBudget p.1)))
    enc encUnary
  have hc := ComputableInPolyTime.unary_min.comp hp
  simpa only [Function.comp_def] using hc

theorem nativeBoundedWidth_bound (p : ℕ × ℕ) :
    2 ^ nativeBoundedWidth p ≤ nativeLayoutFieldBudget p.1 := by
  exact (Nat.pow_le_pow_right (by decide) (min_le_right _ _)).trans
    (Nat.pow_log_le_self 2 (by unfold nativeLayoutFieldBudget; positivity))

theorem nativeBoundedWidth_exact {h e : ℕ} (he : 2 ^ e ≤ nativeLayoutFieldBudget h) :
    nativeBoundedWidth (h,e) = e := by
  apply min_eq_left
  exact (Nat.le_log_iff_pow_le (by decide) (by unfold nativeLayoutFieldBudget; positivity)).2 he

/-- Materialize the exact ordered coefficient list whenever the public
budget admits the requested width. -/
def nativeBoundedEnumeration (p : ℕ × ℕ) : List (List Bool) :=
  Cslib.BitString.enumList (nativeBoundedWidth p)

theorem nativeBoundedEnumeration_polytime :
    ComputableInPolyTime nativeBoundedEnumeration nativeEnumerationEncoding (encList encBits) := by
  apply ComputableInPolyTime.bitsEnumList nativeBoundedWidth_polytime
    (size := fun n => 3 * (25600 * (n + 1)) ^ 2) (by fun_prop)
  intro p
  have hp := nativeBoundedWidth_bound p
  have hle : p.1 ≤ (nativeEnumerationEncoding p).length := by
    simp [nativeEnumerationEncoding]
    omega
  have hc : nativeLayoutFieldBudget p.1 ≤ 25600 * ((nativeEnumerationEncoding p).length + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ hle)
  have hwidth : 2 * nativeBoundedWidth p + 1 ≤ 3 * 2 ^ nativeBoundedWidth p := by
    have := Nat.lt_two_pow_self (n := nativeBoundedWidth p)
    omega
  calc
    _ ≤ 2 ^ nativeBoundedWidth p * (3 * 2 ^ nativeBoundedWidth p) :=
      Nat.mul_le_mul_left _ hwidth
    _ = 3 * (2 ^ nativeBoundedWidth p) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hp.trans hc) 2)

theorem nativeBoundedEnumeration_exact {h e : ℕ} (he : 2 ^ e ≤ nativeLayoutFieldBudget h) :
    nativeBoundedEnumeration (h,e) = (chargedBinaryTails e).1.map residueBoolWord := by
  rw [nativeBoundedEnumeration, nativeBoundedWidth_exact he, native_enumList_eq_counted]

end Papers.LowTotalDegree.Tuple
