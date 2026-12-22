import NativeKernelBitSlots

/-! Ordinary line slot names come from the native first/second point
representatives and the same affine evaluator as the verifier. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeKernelOrdinarySlots

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAffine
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativePointCode
open HaltingLCS.NativeKernelBitNames
open HaltingLCS.NativeCVYLines (pairDifference pairDifference_polytime PairCode pairEncoding)

abbrev Input := ((ℕ × ℕ) × ℕ) × (List Bool × (List (List Bool) × PairCode))
def encInput : Input ↪ List Bool :=
  encPair (encPair (encPair encNat encUnary) encUnary)
    (encPair encBits (encPair (encList encBits) pairEncoding))

def pointsAt (x : Input) : List PointWords :=
  let k := x.1.1.2
  let d := x.1.2
  let a := uncode ((k,d),x.2.2.2.1)
  let b := uncode ((k,d),x.2.2.2.2)
  affineParameters ((x.2.1,a,pairDifference (b,a)),x.2.2.1)

theorem pointsAt_polytime :
    ComputableInPolyTime pointsAt encInput (encList pointWordsEncoding) := by
  have h : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  have kd := h.fst'.fst'.snd'.prod h.fst'.snd'
  have ca := uncode_polytime.comp (kd.prod h.snd'.snd'.snd'.fst')
  have cb := uncode_polytime.comp (kd.prod h.snd'.snd'.snd'.snd')
  have cd := pairDifference_polytime.comp (cb.prod ca)
  exact affineParameters_polytime.comp ((h.snd'.fst'.prod (ca.prod cd)).prod h.snd'.snd'.fst')

def slots (x : Input) : List ℕ :=
  NativeKernelBitSlots.proofSlots (x.1.1,pointsAt x,x.2.2.1)

theorem slots_polytime : ComputableInPolyTime slots encInput (encList encNat) := by
  have h : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  exact NativeKernelBitSlots.proofSlots_polytime.comp
    (h.fst'.fst'.prod (pointsAt_polytime.prod h.snd'.snd'.fst'))

end HaltingLCS.NativeKernelOrdinarySlots

#print axioms HaltingLCS.NativeKernelOrdinarySlots.pointsAt_polytime
#print axioms HaltingLCS.NativeKernelOrdinarySlots.slots_polytime
