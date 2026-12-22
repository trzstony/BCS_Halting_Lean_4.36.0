import NativeFieldMasks
import Mathlib.Tactic

/-! Materialized finite field point/mask alphabets. A caller supplies
a unary public budget for a point-space cardinality. The exactness
theorem requires that the budget admit the requested field width and
dimension. The specialized §4 field/dual seed table meets that bound
from the dimension alone. -/

namespace HaltingLCS.NativeFieldMasks

open Papers.LowTotalDegree.Tuple
open Turing.MultiTapeTM ComputableInPolyTime

abbrev SplitInput := ℕ × ℕ × List Bool
def splitEncoding : SplitInput ↪ List Bool := encPair encUnary (encPair encUnary encBits)

def splitFields (e n : ℕ) (word : List Bool) : List (List Bool) :=
  (List.range n).map fun i => (word.drop (i * e)).take e

theorem splitFields_polytime :
    ComputableInPolyTime (fun p : SplitInput => splitFields p.1 p.2.1 p.2.2)
      splitEncoding (encList encBits) := by
  let eIn := encPair splitEncoding encUnary
  have hparam := fst splitEncoding encUnary
  have hi := snd splitEncoding encUnary
  have he := (fst encUnary (encPair encUnary encBits)).comp hparam
  have hn0 := (snd encUnary (encPair encUnary encBits))
  have hw := ((snd encUnary encBits).comp hn0).comp hparam
  have hn := (fst encUnary encBits).comp hn0
  have hd := bitsDropWithInput hw (unary_mul' hi he)
  exact mapWith (bitsTakeWithInput hd he) id' (range.comp hn)

private theorem splitFields_succ (e n : ℕ) (word : List Bool) :
    splitFields e (n + 1) word = word.take e :: splitFields e n (word.drop e) := by
  unfold splitFields
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.zero_mul, List.drop_zero]
  congr 1
  apply congrArg (fun f : ℕ → List Bool => (List.range n).map f)
  funext i
  simp [List.drop_drop, Nat.succ_mul, Nat.add_comm]

theorem flatten_splitFields {e n : ℕ} {w : List Bool} (hw : w.length = e * n) :
    (splitFields e n w).flatten = w := by
  induction n generalizing w with
  | zero =>
    have hn : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    simp [splitFields, hn]
  | succ n ih =>
    rw [splitFields_succ, List.flatten_cons, ih, List.take_append_drop]
    rw [List.length_drop, hw, Nat.mul_succ]
    omega

theorem splitFields_flatten (e : ℕ) (words : List (List Bool))
    (he : ∀ w ∈ words, w.length = e) :
    splitFields e words.length words.flatten = words := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have hn := he w List.mem_cons_self
    simp only [List.length_cons, List.flatten_cons, splitFields_succ]
    have ht : (w ++ ws.flatten).take e = w := by simp [← hn]
    have hd : (w ++ ws.flatten).drop e = ws.flatten := by simp [← hn]
    rw [ht, hd, ih (fun x hx => he x (List.mem_cons_of_mem _ hx))]

theorem length_flatten_fields (e : ℕ) (words : List (List Bool))
    (he : ∀ w ∈ words, w.length = e) : words.flatten.length = e * words.length := by
  induction words with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatten_cons, List.length_append, he w List.mem_cons_self,
      ih (fun x hx => he x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.mul_succ, Nat.add_comm]

abbrev PointInput := ℕ × ℕ × ℕ
def pointEncoding : PointInput ↪ List Bool := encPair encUnary (encPair encUnary encUnary)

/-- A field-vector table whose coordinates are binary coefficient words.
The width cap in the underlying enumerator guarantees a total polynomial
machine even for input widths that exceed the supplied budget. -/
def pointTable (p : PointInput) : List (List (List Bool)) :=
  (nativeBoundedEnumeration (p.1, p.2.1 * p.2.2)).map (splitFields p.2.1 p.2.2)

theorem pointTable_polytime :
    ComputableInPolyTime pointTable pointEncoding (encList (encList encBits)) := by
  have hb := fst encUnary (encPair encUnary encUnary)
  have hd := snd encUnary (encPair encUnary encUnary)
  have he := (fst encUnary encUnary).comp hd
  have hn := (snd encUnary encUnary).comp hd
  have hl := nativeBoundedEnumeration_polytime.comp (hb.prod (unary_mul' he hn))
  let ez := encPair (encPair encUnary encUnary) encBits
  have hden := fst (encPair encUnary encUnary) encBits
  have hreshape : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => (q.1.1, q.1.2, q.2))
      ez splitEncoding :=
    ((fst encUnary encUnary).comp hden).prod
      (((snd encUnary encUnary).comp hden).prod (snd (encPair encUnary encUnary) encBits))
  exact mapWith (splitFields_polytime.comp hreshape) (he.prod hn) hl

theorem pointTable_exact {budget e n : ℕ} (hb : 2 ^ (e * n) ≤ nativeLayoutFieldBudget budget) :
    pointTable (budget, e, n) = (Cslib.BitString.enumList (e * n)).map (splitFields e n) := by
  unfold pointTable nativeBoundedEnumeration
  rw [nativeBoundedWidth_exact hb]

theorem pointTable_length {budget e n : ℕ} (hb : 2 ^ (e * n) ≤ nativeLayoutFieldBudget budget) :
    (pointTable (budget, e, n)).length = (2 ^ e) ^ n := by
  rw [pointTable_exact hb, List.length_map, Cslib.BitString.length_enumList, Nat.pow_mul]

theorem pointTable_complete {budget e n : ℕ} (hb : 2 ^ (e * n) ≤ nativeLayoutFieldBudget budget)
    {words : List (List Bool)} (hn : words.length = n) (he : ∀ w ∈ words, w.length = e) :
    words ∈ pointTable (budget, e, n) := by
  rw [pointTable_exact hb]
  refine List.mem_map.mpr ⟨words.flatten, ?_, ?_⟩
  · rw [Cslib.BitString.mem_enumList, length_flatten_fields _ _ he, hn]
  · rw [← hn]
    exact splitFields_flatten _ _ he

/-- Distinct admitted source words yield different ordered field vectors. -/
theorem splitFields_injective_on_admitted {e n : ℕ} {a b : List Bool}
    (ha : a.length = e * n) (hb : b.length = e * n)
    (h : splitFields e n a = splitFields e n b) : a = b := by
  have hh := congrArg List.flatten h
  rwa [flatten_splitFields ha, flatten_splitFields hb] at hh

def pairedBudget (target : ℕ) : ℕ := (2 * (target + 2)) ^ 2

theorem pairedBudget_admits (target : ℕ) :
    2 ^ (fieldWidth target * 2) ≤ nativeLayoutFieldBudget (pairedBudget target) := by
  have h₁ : fieldOrder target ≤ 2 * (target + 2) := by
    have hh := order_lt_double target
    omega
  have h₂ := Nat.pow_le_pow_left h₁ 2
  rw [Nat.pow_mul]
  change fieldOrder target ^ 2 ≤ _
  apply h₂.trans
  unfold pairedBudget nativeLayoutFieldBudget
  omega

/-- The printed field/dual-mask table for §4. For positive dimension d,
binary words of width e name both elements and coefficient-dual masks
of the least power of two Q ≥ 2d. Zero dimension emits one empty tuple. -/
def detectorPairs (d : ℕ) : List (List (List Bool)) :=
  if d = 0 then [[]]
  else pointTable (pairedBudget (2 * d), fieldWidth (2 * d), 2)

theorem detectorPairs_polytime :
    ComputableInPolyTime detectorPairs encUnary (encList (encList encBits)) := by
  have ht : ComputableInPolyTime (fun d : ℕ => 2 * d) encUnary encUnary :=
    unary_mul' (const 2) id'
  have hp : ComputableInPolyTime pairedBudget encUnary encUnary := by
    change ComputableInPolyTime (fun t : ℕ => (2 * (t + 2)) ^ 2) encUnary encUnary
    have h := unary_mul' (const 2) (unary_add' id' (const 2))
    simpa only [pow_two] using unary_mul' h h
  have htail := pointTable_polytime.comp ((hp.comp ht).prod
    ((fieldWidth_polytime.comp ht).prod (const 2)))
  change ComputableInPolyTime (fun d : ℕ => if d = 0 then [[]]
    else pointTable (pairedBudget (2 * d), fieldWidth (2 * d), 2)) _ _
  simpa only [decide_eq_true_eq, Function.comp_def] using (id'.decide_eq' (const 0)).ite (const [[]]) htail

theorem detectorPairs_positive_length {d : ℕ} (hd : 0 < d) :
    (detectorPairs d).length = fieldOrder (2 * d) ^ 2 := by
  rw [detectorPairs, ite_eq_right (Nat.ne_of_gt hd)]
  exact pointTable_length (pairedBudget_admits (2 * d))

theorem detectorPairs_complete {d : ℕ} (hd : 0 < d) {u v : List Bool}
    (hu : u.length = fieldWidth (2 * d)) (hv : v.length = fieldWidth (2 * d)) :
    [u, v] ∈ detectorPairs d := by
  rw [detectorPairs, ite_eq_right (Nat.ne_of_gt hd)]
  apply pointTable_complete (pairedBudget_admits (2 * d)) (by simp)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hu
  · have h : x = v := List.mem_singleton.mp hx
    simpa only [h] using hv

end HaltingLCS.NativeFieldMasks

#print axioms HaltingLCS.NativeFieldMasks.pointTable_polytime
#print axioms HaltingLCS.NativeFieldMasks.pointTable_complete
#print axioms HaltingLCS.NativeFieldMasks.splitFields_injective_on_admitted
#print axioms HaltingLCS.NativeFieldMasks.detectorPairs_polytime
#print axioms HaltingLCS.NativeFieldMasks.detectorPairs_positive_length
#print axioms HaltingLCS.NativeFieldMasks.detectorPairs_complete
