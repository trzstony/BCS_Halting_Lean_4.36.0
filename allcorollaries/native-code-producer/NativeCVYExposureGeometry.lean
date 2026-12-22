import NativeCVYDrawOccurrences
import NativeCVYLines
import NativeCVYMoment

/-! Native point exposures for all three scalar CVY tests. Line codes
use the exact first/second-endpoint labels; probe moments are built
by native repeated squaring. -/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HaltingLCS.NativeCVYExposureGeometry

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree
open HaltingLCS.NativeCVYLines (PairCode pairEncoding encPointList pairDifference pairDifference_polytime)
open HaltingLCS.NativeCVYMoment
open ProjectionPCPFieldBitNativeColumns (FieldP fieldPEncoding)
open ProjectionPCPFieldBitNativeAffine ProjectionPCPFieldBitNativePointCode

abbrev Side := List PairCode × List PointWords
def encSide : Side ↪ List Bool := encPair (encList pairEncoding) (encList pointWordsEncoding)

abbrev Geom := ((FieldP × ℕ) × List (List Bool)) × (Side × Side × List PointWords)
def encGeom : Geom ↪ List Bool :=
  encPair (encPair (encPair fieldPEncoding encUnary) (encList encBits))
    (encPair encSide (encPair encSide (encList pointWordsEncoding)))

def fieldParams (g : Geom) : FieldP := g.1.1.1
def innerDim (g : Geom) : ℕ := g.1.1.2
def fieldWords (g : Geom) : List (List Bool) := g.1.2
def outerSide (g : Geom) : Side := g.2.1
def innerSide (g : Geom) : Side := g.2.2.1
def locations (g : Geom) : List PointWords := g.2.2.2

def scalarAt (p : Geom × ℕ) : List Bool := (fieldWords p.1).getD p.2 []
theorem scalarAt_polytime :
    ComputableInPolyTime scalarAt (encPair encGeom encUnary) encBits := by
  exact listGetDWithInput (fst encGeom encUnary).fst'.snd' (snd encGeom encUnary) []

abbrev LineEval := (List Bool × Side) × (ℕ × List Bool)
def encLineEval : LineEval ↪ List Bool :=
  encPair (encPair encBits encSide) (encPair encUnary encBits)

def endpoints (p : LineEval) : PairCode := p.1.2.1.getD p.2.1 (0,0)
theorem endpoints_polytime : ComputableInPolyTime endpoints encLineEval pairEncoding := by
  have h := fst (encPair encBits encSide) (encPair encUnary encBits)
  have j := snd (encPair encBits encSide) (encPair encUnary encBits)
  exact listGetDWithInput h.snd'.fst' j.fst' (0,0)

def linePoint (p : LineEval) : PointWords :=
  let c := endpoints p
  let x := p.1.2.2.getD c.1 []
  let y := p.1.2.2.getD c.2 []
  affineParameter ((p.1.1,x,pairDifference (y,x)),p.2.2)

theorem linePoint_polytime : ComputableInPolyTime linePoint encLineEval pointWordsEncoding := by
  have h := fst (encPair encBits encSide) (encPair encUnary encBits)
  have u := snd (encPair encBits encSide) (encPair encUnary encBits)
  have xy := h.snd'.snd'
  have hx := listGetD_binary (encA := pointWordsEncoding) [] xy endpoints_polytime.fst'
  have hy := listGetD_binary (encA := pointWordsEncoding) [] xy endpoints_polytime.snd'
  have hv := pairDifference_polytime.comp (hy.prod hx)
  exact affineParameter_polytime.comp ((h.fst'.prod (hx.prod hv)).prod u.snd')

abbrev Sample := Geom × (ℕ × ℕ)
def encSample : Sample ↪ List Bool := encPair encGeom (encPair encUnary encUnary)

def ordinaryInnerPoint (p : Sample) : PointWords :=
  linePoint (((fieldParams p.1).2,innerSide p.1),(p.2.1,scalarAt (p.1,p.2.2)))

theorem ordinaryInnerPoint_polytime :
    ComputableInPolyTime ordinaryInnerPoint encSample pointWordsEncoding := by
  have g := fst encGeom (encPair encUnary encUnary)
  have ids := snd encGeom (encPair encUnary encUnary)
  have hu := scalarAt_polytime.comp (g.prod ids.snd')
  exact linePoint_polytime.comp ((g.fst'.fst'.fst'.snd'.prod g.snd'.snd'.fst').prod (ids.fst'.prod hu))

def ordinaryOuterPoint (p : Sample) : PointWords :=
  linePoint (((fieldParams p.1).2,outerSide p.1),(p.2.1,scalarAt (p.1,p.2.2)))

theorem ordinaryOuterPoint_polytime :
    ComputableInPolyTime ordinaryOuterPoint encSample pointWordsEncoding := by
  have g := fst encGeom (encPair encUnary encUnary)
  have ids := snd encGeom (encPair encUnary encUnary)
  have hu := scalarAt_polytime.comp (g.prod ids.snd')
  exact linePoint_polytime.comp ((g.fst'.fst'.fst'.snd'.prod g.snd'.fst').prod (ids.fst'.prod hu))

abbrev PointedSample := Geom × ((ℕ × ℕ) × ℕ)
def encPointedSample : PointedSample ↪ List Bool :=
  encPair encGeom (encPair (encPair encNat encUnary) encUnary)

def pointedOuterPoint (p : PointedSample) : PointWords :=
  let x := (locations p.1).getD p.2.1.1 []
  let v := (outerSide p.1).2.getD p.2.1.2 []
  affineParameter (((fieldParams p.1).2,x,v),scalarAt (p.1,p.2.2))

theorem pointedOuterPoint_polytime :
    ComputableInPolyTime pointedOuterPoint encPointedSample pointWordsEncoding := by
  have g := fst encGeom (encPair (encPair encNat encUnary) encUnary)
  have ids := snd encGeom (encPair (encPair encNat encUnary) encUnary)
  have hu := scalarAt_polytime.comp (g.prod ids.snd')
  have hx := listGetD_binary (encA := pointWordsEncoding) [] g.snd'.snd'.snd' ids.fst'.fst'
  have hv := listGetDWithInput g.snd'.fst'.snd' ids.fst'.snd' []
  exact affineParameter_polytime.comp ((g.fst'.fst'.fst'.snd'.prod (hx.prod hv)).prod hu)

abbrev ProbeSample := Geom × (ℕ × ℕ × ℕ)
def encProbeSample : ProbeSample ↪ List Bool :=
  encPair encGeom (encPair encUnary (encPair encUnary encUnary))

def hiddenProbePoint (p : ProbeSample) : PointWords :=
  let t := scalarAt (p.1,p.2.1)
  let z := (innerSide p.1).2.getD p.2.2.1 []
  let u := scalarAt (p.1,p.2.2.2)
  affineParameter (((fieldParams p.1).2,nativeMoment (((fieldParams p.1),t),innerDim p.1),z),u)

theorem hiddenProbePoint_polytime :
    ComputableInPolyTime hiddenProbePoint encProbeSample pointWordsEncoding := by
  have g := fst encGeom (encPair encUnary (encPair encUnary encUnary))
  have ids := snd encGeom (encPair encUnary (encPair encUnary encUnary))
  have ht := scalarAt_polytime.comp (g.prod ids.fst')
  have hu := scalarAt_polytime.comp (g.prod ids.snd'.snd')
  have hz := listGetDWithInput g.snd'.snd'.fst'.snd' ids.snd'.fst' []
  have hm := nativeMoment_polytime.comp ((g.fst'.fst'.fst'.prod ht).prod g.fst'.fst'.snd')
  exact affineParameter_polytime.comp ((g.fst'.fst'.fst'.snd'.prod (hm.prod hz)).prod hu)

end HaltingLCS.NativeCVYExposureGeometry

#print axioms HaltingLCS.NativeCVYExposureGeometry.ordinaryInnerPoint_polytime
#print axioms HaltingLCS.NativeCVYExposureGeometry.ordinaryOuterPoint_polytime
#print axioms HaltingLCS.NativeCVYExposureGeometry.pointedOuterPoint_polytime
#print axioms HaltingLCS.NativeCVYExposureGeometry.hiddenProbePoint_polytime
