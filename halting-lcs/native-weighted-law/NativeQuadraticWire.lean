import NativeCoefficientProduct

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

/-! Concrete degree-two and degree-four sampled coefficient rows.
The argument is the actual generated alphabet size (in unary). These use
the same verified enumeration and parity machinery as the old emitter. -/
namespace HaltingLCS.NativeQuadraticWire
open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeWordArrays HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeCoefficientProduct
open HaltingLCS.NativeWindowEnumeration (product_polytime)
open Papers.LowTotalDegree.BCSHalting
attribute [local irreducible] words rows

def productVector (p : ProductInput) : Row :=
  let w := words 2 p.1
  repack (words 4 p.1) (multiplyOccurrences (chosen w p.2.1) (chosen w p.2.2))

theorem productVector_polytime :
    ComputableInPolyTime productVector encProduct encBits := by
  let hn := fst encUnary (encPair encBits encBits)
  let hr := snd encUnary (encPair encBits encBits)
  let hw8 := (words_polytime 2).comp hn
  let hw16 := (words_polytime 4).comp hn
  have h := multiplyOccurrences_polytime.comp
    (((chosen_polytime encWord).comp (hw8.prod hr.fst')).prod
      ((chosen_polytime encWord).comp (hw8.prod hr.snd')))
  exact repack_polytime.comp (hw16.prod h)

theorem productVector_length (p : ProductInput) :
    (productVector p).length = (words 4 p.1).length := by
  simp [productVector, repack]

def first (n : ℕ) : List Row := rows ((words 2 n).length)

def second (n : ℕ) : List Row :=
  (WangPatchCompiler.product (first n) (first n)).map (fun p => productVector (n, p))

def secondArray (n : ℕ) : Array Row := (second n).toArray

theorem secondArray_polytime :
    ComputableInPolyTime secondArray encUnary (arrayEnc encBits) := by
  have ha : ComputableInPolyTime first encUnary (encList encBits) := by
    unfold first
    have hd : ComputableInPolyTime (fun n => (words 2 n).length) encUnary encUnary :=
      (length_list encWord).comp (words_polytime 2)
    exact rows_polytime.comp hd
  have hp : ComputableInPolyTime (fun n => WangPatchCompiler.product (first n) (first n))
      encUnary (encList (encPair encBits encBits)) := product_polytime ha ha
  exact (toArray_polytime encBits).comp (mapWithInput hp productVector_polytime)

theorem secondArray_dimensions (n : ℕ) :
    (secondArray n).size = (first n).length ^ 2 ∧
      ∀ r ∈ (secondArray n).toList, r.length = (words 4 n).length := by
  constructor
  · simp [secondArray, second, WangPatchCompiler.product, List.length_flatMap, pow_two]
  · intro r hr
    simp only [secondArray, List.toList_toArray] at hr
    unfold second at hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    exact productVector_length (n,p)

end HaltingLCS.NativeQuadraticWire

#print axioms HaltingLCS.NativeQuadraticWire.productVector_polytime
#print axioms HaltingLCS.NativeQuadraticWire.secondArray_polytime
#print axioms HaltingLCS.NativeQuadraticWire.secondArray_dimensions
