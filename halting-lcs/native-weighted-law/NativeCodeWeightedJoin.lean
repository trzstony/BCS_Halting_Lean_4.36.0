import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic

set_option maxHeartbeats 380000
set_option linter.unusedSimpArgs false

/-! Serialized occurrence-level assembly of the literal and code laws.
Code branches are root-uniform and then split evenly between the two
supplied laws at each root. Equal spelled words remain separate tickets. -/

namespace HaltingLCS.NativeCodeWeightedJoin

open Turing.MultiTapeTM ComputableInPolyTime

abbrev Word (A : Type) := List (A × Bool)
abbrev WeightedRow (A : Type) := Word A × (ℕ × ℕ)
abbrev Rows (A : Type) := List (WeightedRow A)
abbrev RootLaws (A : Type) := Rows A × Rows A
abbrev Input (A : Type) := Rows A × List (RootLaws A) × Word A
abbrev EncodedInput (A : Type) := Rows A × Word A

variable {A : Type}

def encWord (e : A ↪ List Bool) : Word A ↪ List Bool := encList (encPair e encBool)
def encRow (e : A ↪ List Bool) : WeightedRow A ↪ List Bool :=
  encPair (encWord e) (encPair encNat encNat)
def encRows (e : A ↪ List Bool) : Rows A ↪ List Bool := encList (encRow e)
def encRootLaws (e : A ↪ List Bool) : RootLaws A ↪ List Bool := encPair (encRows e) (encRows e)
def encInput (e : A ↪ List Bool) : Input A ↪ List Bool :=
  encPair (encRows e) (encPair (encList (encRootLaws e)) (encWord e))
def encOutput (e : A ↪ List Bool) : EncodedInput A ↪ List Bool := encPair (encRows e) (encWord e)

def scaleRow (p : ℕ × WeightedRow A) : WeightedRow A :=
  (p.2.1,(p.2.2.1,p.2.2.2 * p.1))

def scaleRows (p : ℕ × Rows A) : Rows A := p.2.map (fun w => scaleRow (p.1,w))

def rootBlock (p : ℕ × RootLaws A) : Rows A :=
  scaleRows (p.1,p.2.1) ++ scaleRows (p.1,p.2.2)

def rootRows (p : ℕ × List (RootLaws A)) : Rows A :=
  p.2.flatMap (fun r => rootBlock (p.1,r))

def assemble (p : Input A) : EncodedInput A :=
  (scaleRows (2,p.1) ++ rootRows (4 * p.2.1.length,p.2.1),p.2.2)

theorem scaleRow_polytime (e : A ↪ List Bool) :
    ComputableInPolyTime (scaleRow (A := A)) (encPair encNat (encRow e)) (encRow e) := by
  let hz := snd encNat (encRow e)
  let hq := fst encNat (encRow e)
  exact hz.fst'.prod (hz.snd'.fst'.prod (binary_mul' hz.snd'.snd' hq))

theorem scaleRows_polytime (e : A ↪ List Bool) :
    ComputableInPolyTime (scaleRows (A := A)) (encPair encNat (encRows e)) (encRows e) := by
  let u := encPair encNat (encRows e)
  have hf := (fst u (encRow e)).fst'
  have hw := snd u (encRow e)
  exact mapWithInput (snd encNat (encRows e)) ((scaleRow_polytime e).comp (hf.prod hw))

theorem rootBlock_polytime (e : A ↪ List Bool) :
    ComputableInPolyTime (rootBlock (A := A)) (encPair encNat (encRootLaws e)) (encRows e) := by
  let hq := fst encNat (encRootLaws e)
  let hr := snd encNat (encRootLaws e)
  exact listAppend' ((scaleRows_polytime e).comp (hq.prod hr.fst'))
    ((scaleRows_polytime e).comp (hq.prod hr.snd'))

theorem rootRows_polytime (e : A ↪ List Bool) :
    ComputableInPolyTime (rootRows (A := A))
      (encPair encNat (encList (encRootLaws e))) (encRows e) := by
  let u := encPair encNat (encList (encRootLaws e))
  have hparam := (fst u (encRootLaws e)).fst'
  have hroot := snd u (encRootLaws e)
  exact flatMapWithInput (snd encNat (encList (encRootLaws e)))
    ((rootBlock_polytime e).comp (hparam.prod hroot))

theorem assemble_polytime (e : A ↪ List Bool) :
    ComputableInPolyTime (assemble (A := A)) (encInput e) (encOutput e) := by
  let tail := encPair (encList (encRootLaws e)) (encWord e)
  let hl := fst (encRows e) tail
  let ht := snd (encRows e) tail
  let hr := ht.fst'
  have hk := unary_to_binary.comp ((length_list (encRootLaws e)).comp hr)
  have ha := (scaleRows_polytime e).comp ((const 2).prod hl)
  have hb := (rootRows_polytime e).comp ((binary_mul' (const 4) hk).prod hr)
  exact (listAppend' ha hb).prod ht.snd'

theorem assemble_marker (p : Input A) : (assemble p).2 = p.2.2 := rfl

def wordsOf (rs : Rows A) : List (Word A) := rs.map Prod.fst

theorem scaleRows_words (k : ℕ) (rs : Rows A) :
    wordsOf (scaleRows (k,rs)) = wordsOf rs := by
  simp [wordsOf, scaleRows, scaleRow, List.map_map, Function.comp_def]

theorem rootRows_words (k : ℕ) (rs : List (RootLaws A)) :
    wordsOf (rootRows (k,rs)) = rs.flatMap (fun r => wordsOf r.1 ++ wordsOf r.2) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change wordsOf ((scaleRows (k,r.1) ++ scaleRows (k,r.2)) ++ rootRows (k,rs)) =
      (wordsOf r.1 ++ wordsOf r.2) ++ rs.flatMap (fun t => wordsOf t.1 ++ wordsOf t.2)
    simp only [wordsOf, List.map_append] at ⊢
    exact congrArg₂ (· ++ ·)
      (congrArg₂ (· ++ ·) (scaleRows_words k r.1) (scaleRows_words k r.2)) ih

/-- Literal occurrence order, then the two lists at each root in the given
root order. Duplicate spelled words retain all of their positions. -/
theorem assemble_words (p : Input A) :
    wordsOf (assemble p).1 = wordsOf p.1 ++ p.2.1.flatMap (fun r => wordsOf r.1 ++ wordsOf r.2) := by
  change wordsOf (scaleRows (2,p.1) ++ rootRows (4*p.2.1.length,p.2.1)) = _
  have hadd (r s : Rows A) : wordsOf (r ++ s) = wordsOf r ++ wordsOf s := by
    simp [wordsOf]
  rw [hadd, scaleRows_words, rootRows_words]

def value (r : WeightedRow A) : ℚ := (r.2.1 : ℚ) / r.2.2

def expect (f : Word A → ℚ) (rs : Rows A) : ℚ := (rs.map fun r => value r * f r.1).sum

def totalMass (rs : Rows A) : ℚ := expect (fun _ => 1) rs

theorem scaleRow_exact (k : ℕ) (r : WeightedRow A) :
    value (scaleRow (k,r)) = value r / k := by
  simp only [value, scaleRow, Nat.cast_mul, div_div]

theorem scaleRow_payload (k : ℕ) (r : WeightedRow A) : (scaleRow (k,r)).1 = r.1 := rfl

@[simp] theorem expect_append (f : Word A → ℚ) (r s : Rows A) :
    expect f (r ++ s) = expect f r + expect f s := by simp [expect]

theorem expect_scale (f : Word A → ℚ) (k : ℕ) (rs : Rows A) :
    expect f (scaleRows (k,rs)) = expect f rs / k := by
  induction rs with
  | nil => simp [expect, scaleRows]
  | cons r rs ih =>
    change value (scaleRow (k,r)) * f r.1 + expect f (scaleRows (k,rs)) =
      (value r * f r.1 + expect f rs) / k
    rw [scaleRow_exact, ih]
    simp only [div_eq_mul_inv, add_mul]
    ring

theorem rootRows_expect (f : Word A → ℚ) (k : ℕ) (rs : List (RootLaws A)) :
    expect f (rootRows (k,rs)) = (rs.map (fun r => expect f r.1 / k + expect f r.2 / k)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change expect f
      ((scaleRows (k,r.1) ++ scaleRows (k,r.2)) ++ rootRows (k,rs)) =
      expect f r.1 / k + expect f r.2 / k +
        (rs.map (fun r => expect f r.1 / k + expect f r.2 / k)).sum
    rw [expect_append, expect_append, expect_scale, expect_scale, ih]

/-- Exact occurrence mass for any test function, including the indicator of
a repeated output word. No support aggregation is part of the compiler. -/
theorem assemble_expect (p : Input A) (f : Word A → ℚ) :
    expect f (assemble p).1 = expect f p.1 / 2 +
      (p.2.1.map (fun r => expect f r.1 / (4 * p.2.1.length : ℕ) +
        expect f r.2 / (4 * p.2.1.length : ℕ))).sum := by
  unfold assemble
  rw [expect_append, expect_scale, rootRows_expect]; norm_num

theorem rootRows_total (k : ℕ) (rs : List (RootLaws A))
    (h : ∀ r ∈ rs, totalMass r.1 = 1 ∧ totalMass r.2 = 1) :
    totalMass (rootRows (k,rs)) = 2 * (rs.length : ℚ) / k := by
  change expect (fun _ => 1) (rootRows (k,rs)) = _
  rw [rootRows_expect]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hr := h r List.mem_cons_self
    have htail : ∀ t ∈ rs, totalMass t.1 = 1 ∧ totalMass t.2 = 1 :=
      fun t ht => h t (List.mem_cons_of_mem _ ht)
    change totalMass r.1 / (k : ℚ) + totalMass r.2 / k +
      (rs.map (fun t => totalMass t.1 / (k : ℚ) + totalMass t.2 / k)).sum =
        2 * ((r :: rs).length : ℚ) / k
    have hi := ih htail
    change (rs.map (fun t => totalMass t.1 / (k : ℚ) + totalMass t.2 / k)).sum =
      2 * (rs.length : ℚ) / k at hi
    rw [hr.1, hr.2, hi]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring

theorem assemble_normalized (p : Input A) (hLit : totalMass p.1 = 1)
    (hRoots : ∀ r ∈ p.2.1, totalMass r.1 = 1 ∧ totalMass r.2 = 1)
    (hNonempty : p.2.1 ≠ []) :
    totalMass (assemble p).1 = 1 := by
  have hn : (p.2.1.length : ℚ) ≠ 0 := by
    exact_mod_cast (fun h => hNonempty (List.length_eq_zero_iff.mp h) : p.2.1.length ≠ 0)
  change expect (fun _ => 1)
    (scaleRows (2,p.1) ++ rootRows (4 * p.2.1.length,p.2.1)) = 1
  rw [expect_append, expect_scale]
  change totalMass p.1 / (2 : ℚ) + totalMass (rootRows (4*p.2.1.length,p.2.1)) = 1
  rw [hLit, rootRows_total _ _ hRoots]
  push_cast
  field_simp; ring

end HaltingLCS.NativeCodeWeightedJoin

#print axioms HaltingLCS.NativeCodeWeightedJoin.assemble_polytime
#print axioms HaltingLCS.NativeCodeWeightedJoin.assemble_words
#print axioms HaltingLCS.NativeCodeWeightedJoin.assemble_expect
#print axioms HaltingLCS.NativeCodeWeightedJoin.assemble_normalized
