import NativeCoefficientRows
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

/-! Polynomial-time expansion and canonical repacking of products of the
degree-eight coefficient vectors in the degree-sixteen monomial array.
Two independent seed occurrences are not identified when their values agree. -/

namespace HaltingLCS.NativeCoefficientProduct

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeWordArrays HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeWindowEnumeration (product_polytime)
open Papers.LowTotalDegree.BCSHalting
attribute [local irreducible] words rows

def chosen {A : Type} (w : List A) (r : Row) : List A :=
  (w.zipIdx.filter fun a => r.getD a.2 false).map Prod.fst

theorem chosen_polytime {A : Type} (ea : A ↪ List Bool) :
    ComputableInPolyTime (fun p : List A × Row => chosen p.1 p.2)
      (encPair (encList ea) encBits) (encList ea) := by
  unfold chosen
  let ez := encPair ea encUnary
  let ei := encPair (encList ea) encBits
  have hindex := (zipIdx ea).comp (fst (encList ea) encBits)
  have hkeep := bitsGetDWithInput (fst ei ez).snd' (snd ei ez).snd' false
  exact (map (fst ea encUnary)).comp (filterWithInput hindex hkeep)

def multiplyOccurrences (a b : List Word) : List Word :=
  a.flatMap fun x => b.map (x ++ ·)

theorem multiplyOccurrences_polytime :
    ComputableInPolyTime (fun p : List Word × List Word => multiplyOccurrences p.1 p.2)
      (encPair (encList encWord) (encList encWord)) (encList encWord) := by
  unfold multiplyOccurrences
  let ew := encList encWord
  let ei := encPair ew ew
  let ep := encPair ei encWord
  refine flatMapWithInput (fst ew ew) ?_
  refine mapWithInput ((fst ei encWord).snd') ?_
  exact listAppend' (fst ep encWord).snd' (snd ep encWord)

def occurrenceParity (w : Word) (xs : List Word) : Bool :=
  xs.foldl (fun b a => b ^^ (a == w)) false

theorem occurrenceParity_polytime :
    ComputableInPolyTime (fun p : List Word × Word => occurrenceParity p.2 p.1)
      (encPair (encList encWord) encWord) encBool := by
  let x := encList encWord
  let ep := encPair (encPair encWord encBool) encWord
  have hstep : ComputableInPolyTime (fun p : (Word × Bool) × Word => p.1.2 ^^ (p.2 == p.1.1))
      ep encBool := by
    fun_prop
  exact foldlWith (encA := encWord) (encL := x) (encB := encBool)
    (par := Prod.snd) (list := Prod.fst) (step := fun w b a => b ^^ (a == w))
    (snd x encWord) (fst x encWord) (const false) hstep
    (B := fun _ => 1) (.const 1) (fun _ _ _ => by cases List.foldl _ _ _ <;> rfl)

def repack (w : List Word) (xs : List Word) : Row := w.map (fun v => occurrenceParity v xs)

theorem repack_polytime :
    ComputableInPolyTime (fun p : List Word × List Word => repack p.1 p.2)
      (encPair (encList encWord) (encList encWord)) encBits := by
  let ew := encList encWord
  let ei := encPair ew ew
  exact mapToBitsWithInput (enc := encWord) (fst ew ew)
    (occurrenceParity_polytime.comp ((fst ei encWord).snd'.prod (snd ei encWord)))

abbrev ProductInput := ℕ × Row × Row
def encProduct : ProductInput ↪ List Bool := encPair encUnary (encPair encBits encBits)

def productVector (p : ProductInput) : Row :=
  let w := words 8 p.1
  repack (words 16 p.1) (multiplyOccurrences (chosen w p.2.1) (chosen w p.2.2))

theorem productVector_polytime :
    ComputableInPolyTime productVector encProduct encBits := by
  let hn := fst encUnary (encPair encBits encBits)
  let hr := snd encUnary (encPair encBits encBits)
  let hw8 := (words_polytime 8).comp hn
  let hw16 := (words_polytime 16).comp hn
  have h := multiplyOccurrences_polytime.comp
    (((chosen_polytime encWord).comp (hw8.prod hr.fst')).prod
      ((chosen_polytime encWord).comp (hw8.prod hr.snd')))
  exact repack_polytime.comp (hw16.prod h)

theorem productVector_length (p : ProductInput) :
    (productVector p).length = (words 16 p.1).length := by
  simp [productVector, repack]

def first (n : ℕ) : List Row := rows ((words 8 n).length)

def second (n : ℕ) : List Row :=
  (WangPatchCompiler.product (first n) (first n)).map (fun p => productVector (n, p))

def secondArray (n : ℕ) : Array Row := (second n).toArray

theorem secondArray_polytime :
    ComputableInPolyTime secondArray encUnary (arrayEnc encBits) := by
  have ha : ComputableInPolyTime first encUnary (encList encBits) := by
    unfold first
    have hd : ComputableInPolyTime (fun n => (words 8 n).length) encUnary encUnary :=
      (length_list encWord).comp (words_polytime 8)
    exact rows_polytime.comp hd
  have hp : ComputableInPolyTime (fun n => WangPatchCompiler.product (first n) (first n))
      encUnary (encList (encPair encBits encBits)) := product_polytime ha ha
  exact (toArray_polytime encBits).comp (mapWithInput hp productVector_polytime)

theorem secondArray_dimensions (n : ℕ) :
    (secondArray n).size = (first n).length ^ 2 ∧
      ∀ r ∈ (secondArray n).toList, r.length = (words 16 n).length := by
  constructor
  · simp [secondArray, second, WangPatchCompiler.product, List.length_flatMap, pow_two]
  · intro r hr
    simp only [secondArray, List.toList_toArray] at hr
    unfold second at hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    exact productVector_length (n,p)

end HaltingLCS.NativeCoefficientProduct

#print axioms HaltingLCS.NativeCoefficientProduct.productVector_polytime
#print axioms HaltingLCS.NativeCoefficientProduct.secondArray_polytime
#print axioms HaltingLCS.NativeCoefficientProduct.secondArray_dimensions
