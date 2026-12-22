import NativeKernelCurveSlots
import NativeKernelPartialMatrix

/-! Construct the two native punctured-curve inputs from arithmetic draw
labels. Partial-node labels index two points concatenated in radix
order; input-link labels index the original product grid in the same
little-endian order as the proof's grid embedding. -/
set_option autoImplicit false
set_option maxHeartbeats 570000
namespace HaltingLCS.NativeKernelCurveInputs

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeFieldMasks HaltingLCS.NativePartialNodes
open HaltingLCS.NativeKernelBitNames
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativePointCode
open HaltingLCS.NativeKernelResources (budget budget_polytime)

abbrev DrawData := ℕ × (ℕ × ℕ)
def encDrawData : DrawData ↪ List Bool := encPair encUnary (encPair encNat encNat)

def fieldWords (n : ℕ) := (kernelFieldSetup n).2.2
def modulus (n : ℕ) := (kernelFieldSetup n).2.1.getD []
def width (n : ℕ) := fieldWidth (kernelTarget n)
def zero (n : ℕ) := (fieldWords n).getD 0 []

theorem fieldWords_polytime :
    ComputableInPolyTime fieldWords encUnary (encList encBits) :=
  kernelFieldSetup_polytime.snd'.snd'
theorem modulus_polytime : ComputableInPolyTime modulus encUnary encBits :=
  kernelFieldSetup_polytime.snd'.fst'.optionGetDWithInput (const [])
theorem width_polytime : ComputableInPolyTime width encUnary encUnary :=
  fieldWidth_polytime.comp kernelTarget_polytime
theorem zero_polytime : ComputableInPolyTime zero encUnary encBits :=
  listGetDWithInput fieldWords_polytime (const 0) []

def noise (p : DrawData) : PointWords :=
  uncode ((width p.1,kernelM p.1 + kernelM p.1 + 1),p.2.2)

theorem noise_polytime : ComputableInPolyTime noise encDrawData pointWordsEncoding := by
  have x := fst encUnary (encPair encNat encNat)
  have hk := width_polytime.comp x
  have hm := kernelM_polytime.comp x
  exact uncode_polytime.comp ((hk.prod (unary_add' (unary_add' hm hm) (const 1))).prod
    (snd encUnary (encPair encNat encNat)).snd')

abbrev PartialData := ℕ × ℕ
def encPartialData : PartialData ↪ List Bool := encPair encUnary encNat

def partialPoint (x : PartialData) : PointWords :=
  uncode ((width x.1,kernelM x.1 + kernelM x.1),x.2)

theorem partialPoint_polytime : ComputableInPolyTime partialPoint encPartialData pointWordsEncoding := by
  have x := fst encUnary encNat
  have hk := width_polytime.comp x
  have hm := kernelM_polytime.comp x
  exact uncode_polytime.comp ((hk.prod (unary_add' hm hm)).prod (snd encUnary encNat))

def partialNodeInput (x : PartialData) : NodeInput :=
  let m := kernelM x.1
  let ws := fieldWords x.1
  let z := partialPoint x
  (zero x.1,zero x.1,(ws.drop 1).take (m+1),ws.take (kernelH x.1),z.take m,z.drop m)

attribute [local irreducible] fieldWords zero partialPoint kernelM kernelH

theorem partialNodeInput_polytime : ComputableInPolyTime partialNodeInput encPartialData encNodeInput := by
  have n := fst encUnary encNat
  have hm := kernelM_polytime.comp n
  have hh := kernelH_polytime.comp n
  have hw := fieldWords_polytime.comp n
  have hz := zero_polytime.comp n
  have h := partialPoint_polytime
  have ht : ComputableInPolyTime (fun x : PartialData =>
      ((fieldWords x.1).drop 1).take (kernelM x.1+1)) encPartialData (encList encBits) :=
    listTakeWithInput (listDropWithInput hw (const 1)) (unary_add' hm (const 1))
  have hg : ComputableInPolyTime (fun x : PartialData =>
      (fieldWords x.1).take (kernelH x.1)) encPartialData (encList encBits) := listTakeWithInput hw hh
  have hi : ComputableInPolyTime (fun x : PartialData =>
      (partialPoint x).take (kernelM x.1)) encPartialData (encList encBits) := listTakeWithInput h hm
  have hj : ComputableInPolyTime (fun x : PartialData =>
      (partialPoint x).drop (kernelM x.1)) encPartialData (encList encBits) := listDropWithInput h hm
  unfold partialNodeInput
  exact hz.prod (hz.prod (ht.prod (hg.prod (hi.prod hj))))

def partialValues (x : PartialData) : List PointWords := nodes (partialNodeInput x)

attribute [local irreducible] partialNodeInput NativePartialNodes.nodes

theorem partialValues_polytime : ComputableInPolyTime partialValues encPartialData
    (encList pointWordsEncoding) := by
  unfold partialValues
  exact nodes_polytime.comp partialNodeInput_polytime

abbrev InputDigit := (ℕ × ℕ) × ℕ
def encInputDigit : InputDigit ↪ List Bool := encPair (encPair encUnary encNat) encUnary

def linkDigit (x : InputDigit) : List Bool :=
  let h := kernelH x.1.1
  Cslib.BitString.lowBits (width x.1.1) ((x.1.2 / h ^ x.2) % h)

theorem linkDigit_polytime : ComputableInPolyTime linkDigit encInputDigit encBits := by
  have x := fst (encPair encUnary encNat) encUnary
  have hh := unary_to_binary.comp (kernelH_polytime.comp x.fst')
  have hp := binary_pow' hh (snd (encPair encUnary encNat) encUnary)
  have hj := binary_div.comp (x.snd'.prod hp)
  exact bitsLow (width_polytime.comp x.fst') (binary_mod.comp (hj.prod hh))

def linkLocation (p : ℕ × ℕ) : PointWords :=
  let z := zero p.1
  NativePartialNodes.wireTag z (List.replicate (kernelM p.1) z)
    ((List.range (kernelM p.1)).map (fun i => linkDigit (p,i)))

attribute [local irreducible] linkDigit width modulus

theorem linkLocation_polytime :
    ComputableInPolyTime linkLocation (encPair encUnary encNat) pointWordsEncoding := by
  have n := fst encUnary encNat
  have hm := kernelM_polytime.comp n
  have hz := zero_polytime.comp n
  have hds : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (kernelM p.1)).map (fun i => linkDigit (p,i)))
      (encPair encUnary encNat) (encList encBits) :=
    mapWithInput (range.comp hm) linkDigit_polytime
  unfold linkLocation
  exact wireTag_polytime.comp (hz.prod ((replicate hm hz).prod hds))

def linkValues (p : ℕ × ℕ) : List PointWords := [linkLocation p]

theorem linkValues_polytime :
    ComputableInPolyTime linkValues (encPair encUnary encNat) (encList pointWordsEncoding) :=
  linkLocation_polytime.cons' (const [])

def curveInput (link : Bool) (x : DrawData) : NativeKernelCurveSlots.Input :=
  ((x.1,(budget x.1,width x.1),modulus x.1),fieldWords x.1,
    (if link then linkValues (x.1,x.2.1) else partialValues (x.1,x.2.1)),noise x)

attribute [local irreducible] partialValues linkValues noise budget

theorem curveInput_polytime (link : Bool) :
    ComputableInPolyTime (curveInput link) encDrawData NativeKernelCurveSlots.encInput := by
  have n := fst encUnary (encPair encNat encNat)
  have p := n.prod (snd encUnary (encPair encNat encNat)).fst'
  have hb := budget_polytime.comp n
  have hk := width_polytime.comp n
  have hm := modulus_polytime.comp n
  have hw := fieldWords_polytime.comp n
  have hc := (unary_to_binary.comp n).prod ((hb.prod hk).prod hm)
  unfold curveInput
  cases link
  · exact hc.prod (hw.prod ((partialValues_polytime.comp p).prod noise_polytime))
  · exact hc.prod (hw.prod ((linkValues_polytime.comp p).prod noise_polytime))

attribute [local irreducible] curveInput

def partialSlots (x : DrawData) : List ℕ := NativeKernelCurveSlots.proofSlots (curveInput false x)
def linkSlots (x : DrawData) : List ℕ := NativeKernelCurveSlots.linkSlots (curveInput true x,x.2.1)

theorem partialSlots_polytime : ComputableInPolyTime partialSlots encDrawData (encList encNat) :=
  NativeKernelCurveSlots.proofSlots_polytime.comp (curveInput_polytime false)

theorem linkSlots_polytime : ComputableInPolyTime linkSlots encDrawData (encList encNat) :=
  NativeKernelCurveSlots.linkSlots_polytime.comp
    ((curveInput_polytime true).prod (snd encUnary (encPair encNat encNat)).fst')

end HaltingLCS.NativeKernelCurveInputs

#print axioms HaltingLCS.NativeKernelCurveInputs.partialSlots_polytime
#print axioms HaltingLCS.NativeKernelCurveInputs.linkSlots_polytime
