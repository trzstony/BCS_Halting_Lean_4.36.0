import NativeDetectorFidelity
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeFourier

set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency true

/-! Independent native word arithmetic for a Section 3 Fourier occurrence.
The view compiler supplies the two pulled masks, question names and the
two independent mask words. This module retains every nonzero tagged
letter with its exact sign and physical position. -/

namespace HaltingLCS.NativeCodeFourierWords

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting
open Papers.LowTotalDegree.Tuple (nativeFieldBit nativeFieldBit_add)
open HaltingLCS.NativeDetectorFidelity (bitZ bitZ_nativeFieldBit nativeFieldBit_bitZ)
open HaltingLCSCodeRelations
open CVYBase (Bits)

abbrev Mask := List Bool
abbrev Name := Bool × ℕ × Mask
abbrev Signed := Name × Bool
abbrev Word := List Signed

def encName : Name ↪ List Bool := encPair encBool (encPair encNat encBits)
def encSigned : Signed ↪ List Bool := encPair encName encBool
def encWord : Word ↪ List Bool := encList encSigned

abbrev Controls := (ℕ × ℕ) × (Mask × Mask) × (Mask × Mask)
def encMaskPair : (Mask × Mask) ↪ List Bool := encPair encBits encBits
def encControls : Controls ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encMaskPair encMaskPair)

def letter (side : Bool) (q : ℕ) (p : Mask) (neg : Bool) : Word :=
  if p.any (fun b => b) then [((side,q,p),neg)] else []

theorem letter_polytime {A : Type} {ea : A ↪ List Bool} {f : A → Mask} {g : A → ℕ}
    (side neg : Bool) (hf : ComputableInPolyTime f ea encBits)
    (hg : ComputableInPolyTime g ea encNat) :
    ComputableInPolyTime (fun a => letter side (g a) (f a) neg) ea encWord := by
  have ha : ComputableInPolyTime (fun a => (f a).any (fun b => b)) ea encBool :=
    bitsAnyWithInput hf (snd ea encBool)
  have hl : ComputableInPolyTime (fun a => [((side,g a,f a),neg)] : A → Word) ea encWord :=
    (((const side).prod (hg.prod hf)).prod (const neg)).cons' (const [])
  exact ha.ite hl (const [])

def fourierWord (p : Controls) : Word :=
  let a := p.1.1
  let b := p.1.2
  let ⟨l,t⟩ := p.2.1
  let ⟨r,u⟩ := p.2.2
  letter false a (t.zipWith Bool.xor l) true ++ letter false a t false ++
    letter true b u true ++ letter true b (u.zipWith Bool.xor r) false

attribute [local irreducible] letter

theorem fourierWord_polytime : ComputableInPolyTime fourierWord encControls encWord := by
  have hq := fst (encPair encNat encNat) (encPair encMaskPair encMaskPair)
  have hm := snd (encPair encNat encNat) (encPair encMaskPair encMaskPair)
  have ha := hq.fst'
  have hb := hq.snd'
  have hl := hm.fst'.fst'
  have ht := hm.fst'.snd'
  have hr := hm.snd'.fst'
  have hu := hm.snd'.snd'
  have h₁ := letter_polytime false true (bitsZipWithInput Bool.xor ht hl) ha
  have h₂ := letter_polytime false false ht ha
  have h₃ := letter_polytime true true hu hb
  have h₄ := letter_polytime true false (bitsZipWithInput Bool.xor hu hr) hb
  unfold fourierWord
  exact listAppend' (listAppend' (listAppend' h₁ h₂) h₃) h₄

attribute [local semireducible] letter

def rowOf {n : ℕ} (x : Bits (Fin n)) : Mask := List.ofFn (fun i => nativeFieldBit (x i))

theorem rowOf_add {n : ℕ} (a b : Bits (Fin n)) :
    rowOf (a+b) = (rowOf a).zipWith Bool.xor (rowOf b) := by
  apply List.ext_getElem
  · simp [rowOf, List.length_zipWith]
  · intro i hi hj
    simp only [rowOf, List.getElem_ofFn, List.getElem_zipWith, Pi.add_apply, nativeFieldBit_add]

theorem rowOf_any {n : ℕ} (a : Bits (Fin n)) : ((rowOf a).any fun b => b) = true ↔ a ≠ 0 := by
  constructor
  · intro h hz
    obtain ⟨b,hb,hi⟩ := List.any_eq_true.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    subst a
    simp [nativeFieldBit] at hi
  · intro h
    by_contra hh
    apply h
    funext i
    have hi : nativeFieldBit (a i) = false := by
      by_contra he
      have he' : nativeFieldBit (a i) = true := by
        cases hbit : nativeFieldBit (a i) <;> simp_all
      exact hh (List.any_eq_true.mpr ⟨nativeFieldBit (a i),List.mem_ofFn.mpr ⟨i,rfl⟩,he'⟩)
    have hval := congrArg bitZ hi
    change a i = 0
    simpa only [bitZ_nativeFieldBit, show bitZ false = 0 by rfl] using hval

def tag {n : ℕ} (side : Bool) (question : ℕ) (p : {x : Bits (Fin n) // x ≠ 0}) : Name :=
  (side, question, rowOf p.val)

theorem letter_exact {n : ℕ} (side : Bool) (question : ℕ) (p : Bits (Fin n)) (neg : Bool) :
    letter side question (rowOf p) neg = maskLetter (tag side question) p neg := by
  classical
  by_cases hp : p = 0
  · have hf : ((rowOf p).any fun b => b) = false := by
      have hnot : ¬ ((rowOf p).any fun b => b) = true := fun h => (rowOf_any p).mp h hp
      cases h : ((rowOf p).any fun b => b) <;> simp_all
    simp only [letter, hf, Bool.false_eq_true, ite_false, maskLetter, dite_eq_left hp]
  · have ht := (rowOf_any p).mpr hp
    simp [letter, maskLetter, hp, ht, tag]

theorem fourierWord_exact {i j : ℕ} (a b : ℕ)
    (l t : Bits (Fin i)) (r u : Bits (Fin j)) :
    fourierWord ((a,b),(rowOf l,rowOf t),(rowOf r,rowOf u)) =
      namedComparisonWord (tag false a) (tag true b) l t r u := by
  simp only [fourierWord, ← rowOf_add, letter_exact, namedComparisonWord]

end HaltingLCS.NativeCodeFourierWords

#print axioms HaltingLCS.NativeCodeFourierWords.fourierWord_polytime
#print axioms HaltingLCS.NativeCodeFourierWords.fourierWord_exact
