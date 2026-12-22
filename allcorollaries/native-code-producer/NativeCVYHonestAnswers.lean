import NativeCVYHonestGrid
import NativeCVYSampledCoefficients
import NativeCVYBinaryLiftEvaluation
import NativeCVYPackets

/-! Native CVY answers from one dense honest Boolean assignment and the
test producer's same ordered geometry. The actual question keys determine
the answer; sampled comparison masks and hidden probe parameters are
never used as extra answer inputs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeCVYHonestAnswers

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple
open HaltingLCS.NativeCVYPackets
open HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDrawOccurrences (Outer encOuter)
open HaltingLCS.NativeCVYLines (manuscriptBudget manuscriptBudget_polytime)
open ProjectionPCPFieldBitNativePointCode
open NativeKernelPaddedInterpolation (Word Words encWords)

abbrev State := (Geom × NativeCVYHonestGrid.Geometry) × Word
def encState : State ↪ List Bool :=
  encPair (encPair encGeom NativeCVYHonestGrid.encGeometry) encBits

abbrev OuterRequest := State × Outer
def encOuterRequest : OuterRequest ↪ List Bool := encPair encState encOuter
abbrev OuterSample := OuterRequest × ℕ
def encOuterSample : OuterSample ↪ List Bool := encPair encOuterRequest encUnary

def outerPointWord (p : OuterSample) : PointWords :=
  p.1.2.elim
    (fun l => ordinaryOuterPoint (p.1.1.1.1,l,p.2))
    (fun iv => pointedOuterPoint (p.1.1.1.1,iv,p.2))

theorem outerPointWord_polytime : ComputableInPolyTime outerPointWord encOuterSample pointWordsEncoding := by
  let p := fst encOuterRequest encUnary
  let u := snd encOuterRequest encUnary
  have h := p.snd'
  apply sumElimWithInput (value := fun p : OuterSample => p.1.2)
    (left := fun p l => ordinaryOuterPoint (p.1.1.1.1,l,p.2))
    (right := fun p iv => pointedOuterPoint (p.1.1.1.1,iv,p.2)) h
  · let f := fst encOuterSample encUnary
    exact ordinaryOuterPoint_polytime.comp ((p.fst'.fst'.fst'.comp f).prod
      ((snd encOuterSample encUnary).prod (u.comp f)))
  · let e := encPair encNat encUnary
    let f := fst encOuterSample e
    exact pointedOuterPoint_polytime.comp ((p.fst'.fst'.fst'.comp f).prod
      ((snd encOuterSample e).prod (u.comp f)))

def outerSample (p : OuterSample) : NativeCVYSampledCoefficients.Sample :=
  let s := p.1.1
  (scalarAt (s.1.1,p.2), NativeCVYHonestGrid.gridWord (s.1.2,s.2,outerPointWord p))

theorem outerSample_polytime : ComputableInPolyTime outerSample encOuterSample NativeCVYSampledCoefficients.encSample := by
  let p := (fst encOuterRequest encUnary).fst'
  have u := snd encOuterRequest encUnary
  exact (scalarAt_polytime.comp (p.fst'.fst'.prod u)).prod
    (NativeCVYHonestGrid.gridWord_polytime.comp (p.fst'.snd'.prod (p.snd'.prod outerPointWord_polytime)))

def outerSamples (r : OuterRequest) : NativeCVYSampledCoefficients.Samples :=
  let g := r.1.1.1
  (fieldParams g,(List.range (fieldWords g).length).map (fun u => outerSample (r,u)))

theorem outerSamples_polytime : ComputableInPolyTime outerSamples encOuterRequest
    NativeCVYSampledCoefficients.encSamples := by
  let g := (fst encState encOuter).fst'.fst'
  have h := (length_list encBits).comp g.fst'.snd'
  exact g.fst'.fst'.fst'.prod (mapWithInput (f := fun r u => outerSample (r,u))
    (unary_range' h) outerSample_polytime)

def liftCount (g : Geom) : ℕ := min (fieldWords g).length (2^(innerDim g))

theorem liftCount_polytime : ComputableInPolyTime liftCount encGeom encUnary := by
  let g : ComputableInPolyTime (id : Geom → Geom) encGeom encGeom := id'
  exact binary_min_unary' ((length_list encBits).comp g.fst'.snd')
    (binary_two_pow.comp g.fst'.fst'.snd')

def outerCoefficients (r : OuterRequest) : Words :=
  NativeCVYSampledCoefficients.allCoeffs (outerSamples r,liftCount r.1.1.1)

theorem outerCoefficients_polytime : ComputableInPolyTime outerCoefficients encOuterRequest encWords :=
  NativeCVYSampledCoefficients.allCoeffs_polytime.comp
    (outerSamples_polytime.prod (liftCount_polytime.comp (fst encState encOuter).fst'.fst'))

abbrev InnerRequest := (Geom × Words) × (ℕ ⊕ (ℕ × ℕ))
def encInnerRequest : InnerRequest ↪ List Bool :=
  encPair (encPair encGeom encWords) (encSum encUnary (encPair encUnary encUnary))
abbrev InnerSample := InnerRequest × ℕ
def encInnerSample : InnerSample ↪ List Bool := encPair encInnerRequest encUnary

def innerPointWord (p : InnerSample) : PointWords :=
  p.1.2.elim
    (fun l => ordinaryInnerPoint (p.1.1.1,l,p.2))
    (fun tz => hiddenProbePoint (p.1.1.1,tz.1,tz.2,p.2))

theorem innerPointWord_polytime : ComputableInPolyTime innerPointWord encInnerSample pointWordsEncoding := by
  let p := fst encInnerRequest encUnary
  let u := snd encInnerRequest encUnary
  apply sumElimWithInput (value := fun p : InnerSample => p.1.2)
    (left := fun p l => ordinaryInnerPoint (p.1.1.1,l,p.2))
    (right := fun p tz => hiddenProbePoint (p.1.1.1,tz.1,tz.2,p.2)) p.snd'
  · let f := fst encInnerSample encUnary
    exact ordinaryInnerPoint_polytime.comp ((p.fst'.fst'.comp f).prod
      ((snd encInnerSample encUnary).prod (u.comp f)))
  · let e := encPair encUnary encUnary
    let f := fst encInnerSample e
    let tz := snd encInnerSample e
    exact hiddenProbePoint_polytime.comp ((p.fst'.fst'.comp f).prod
      (tz.fst'.prod (tz.snd'.prod (u.comp f))))

def innerSample (p : InnerSample) : NativeCVYSampledCoefficients.Sample :=
  let g := p.1.1.1
  (scalarAt (g,p.2),NativeCVYBinaryLiftEvaluation.liftWord
    (fieldParams g,p.1.1.2,innerPointWord p))

theorem innerSample_polytime : ComputableInPolyTime innerSample encInnerSample NativeCVYSampledCoefficients.encSample := by
  let p := fst encInnerRequest encUnary
  let g := p.fst'.fst'
  exact (scalarAt_polytime.comp (g.prod (snd encInnerRequest encUnary))).prod
    (NativeCVYBinaryLiftEvaluation.liftWord_polytime.comp
      (g.fst'.fst'.fst'.prod (p.fst'.snd'.prod innerPointWord_polytime)))

def innerSamples (p : InnerRequest) : NativeCVYSampledCoefficients.Samples :=
  let g := p.1.1
  (fieldParams g,(List.range (fieldWords g).length).map (fun u => innerSample (p,u)))

theorem innerSamples_polytime : ComputableInPolyTime innerSamples encInnerRequest
    NativeCVYSampledCoefficients.encSamples := by
  let g := (fst (encPair encGeom encWords) (encSum encUnary (encPair encUnary encUnary))).fst'
  have h := (length_list encBits).comp g.fst'.snd'
  exact g.fst'.fst'.fst'.prod (mapWithInput (f := fun r u => innerSample (r,u))
    (unary_range' h) innerSample_polytime)

def aliceCoefficients (p : State × AliceKey) : Words :=
  let g := p.1.1.1
  NativeCVYSampledCoefficients.allCoeffs
    (innerSamples ((g,outerCoefficients (p.1,p.2.1)),p.2.2),innerDim g + 1)

def encAliceRequest : (State × AliceKey) ↪ List Bool := encPair encState encAliceKey

theorem aliceCoefficients_polytime : ComputableInPolyTime aliceCoefficients encAliceRequest encWords := by
  let st := fst encState encAliceKey
  let key := snd encState encAliceKey
  let g := st.fst'.fst'
  have hC := outerCoefficients_polytime.comp (st.prod key.fst')
  exact NativeCVYSampledCoefficients.allCoeffs_polytime.comp
    ((innerSamples_polytime.comp ((g.prod hC).prod key.snd')).prod
      (unary_add' g.fst'.fst'.snd' (const 1)))

def aliceAnswer (p : State × AliceKey) : Word := (aliceCoefficients p).flatten
theorem aliceAnswer_polytime : ComputableInPolyTime aliceAnswer encAliceRequest encBits :=
  bitsFlatten aliceCoefficients_polytime

abbrev BobRequest := State × BobKey
def encBobRequest : BobRequest ↪ List Bool := encPair encState encBobKey

def innerBob (p : State × (Outer × ℕ)) : Word :=
  let g := p.1.1.1
  NativeCVYBinaryLiftEvaluation.liftWord (fieldParams g,
    outerCoefficients (p.1,p.2.1),(innerSide g).2.getD p.2.2 [])

def outerBob (p : State × ℕ) : Word :=
  let g := p.1.1.1
  NativeCVYHonestGrid.gridWord (p.1.1.2,p.1.2,(outerSide g).2.getD p.2 [])

def inputBob (p : State × ℕ) : Word := [p.1.2.getD p.2 false]

def bobAnswer (p : BobRequest) : Word :=
  p.2.elim (fun q => innerBob (p.1,q)) (fun q =>
    q.elim (fun i => outerBob (p.1,i)) (fun i => inputBob (p.1,i)))

theorem innerBob_polytime :
    ComputableInPolyTime innerBob (encPair encState (encPair encOuter encNat)) encBits := by
  let z := fst encState (encPair encOuter encNat)
  let k := snd encState (encPair encOuter encNat)
  let g := z.fst'.fst'
  have hC := outerCoefficients_polytime.comp (z.prod k.fst')
  have x := listGetD_binary (encA := pointWordsEncoding) [] g.snd'.snd'.fst'.snd' k.snd'
  exact NativeCVYBinaryLiftEvaluation.liftWord_polytime.comp (g.fst'.fst'.fst'.prod (hC.prod x))

theorem outerBob_polytime :
    ComputableInPolyTime outerBob (encPair encState encNat) encBits := by
  let z := fst encState encNat
  let g := z.fst'.fst'
  have x := listGetD_binary (encA := pointWordsEncoding) [] g.snd'.fst'.snd' (snd encState encNat)
  exact NativeCVYHonestGrid.gridWord_polytime.comp (z.fst'.snd'.prod (z.snd'.prod x))

theorem inputBob_polytime :
    ComputableInPolyTime inputBob (encPair encState encNat) encBits := by
  let z := fst encState encNat
  have b := listGetD_binary (encA := encBool) (encL := encBits) false z.snd' (snd encState encNat)
  exact listToBits.comp (b.cons' (const []))

def rightBob (p : State × (ℕ ⊕ ℕ)) : Word :=
  p.2.elim (fun i => outerBob (p.1,i)) (fun i => inputBob (p.1,i))

theorem rightBob_polytime :
    ComputableInPolyTime rightBob (encPair encState (encSum encNat encNat)) encBits := by
  let e := encPair encState (encSum encNat encNat)
  let s := (fst encState (encSum encNat encNat)).comp (fst e encNat)
  let i := snd e encNat
  exact sumElimWithInput (value := Prod.snd) (left := fun p i => outerBob (p.1,i))
    (right := fun p i => inputBob (p.1,i)) (snd encState (encSum encNat encNat))
    (outerBob_polytime.comp (s.prod i)) (inputBob_polytime.comp (s.prod i))

theorem bobAnswer_polytime : ComputableInPolyTime bobAnswer encBobRequest encBits := by
  let l := encPair encOuter encNat
  let r := encSum encNat encNat
  let z := fst encState encBobKey
  exact sumElimWithInput (value := Prod.snd) (left := fun p q => innerBob (p.1,q))
    (right := fun p q => rightBob (p.1,q)) (snd encState encBobKey)
    (innerBob_polytime.comp ((z.comp (fst encBobRequest l)).prod (snd encBobRequest l)))
    (rightBob_polytime.comp ((z.comp (fst encBobRequest r)).prod (snd encBobRequest r)))

/-- The designated Bob input key returns the original dense assignment
at that exact coordinate, without any interpolated value. -/
theorem bobAnswer_input (q : State) (i : ℕ) :
    bobAnswer (q,.inr (.inr i)) = [q.2.getD i false] := rfl

def aliceEntry (p : State × AliceKey) : ℕ × Word :=
  (2 * aliceID p.2,aliceAnswer p)
theorem aliceEntry_polytime :
    ComputableInPolyTime aliceEntry encAliceRequest (encPair encNat encBits) :=
  (binary_mul' (const 2) (aliceID_polytime.comp (snd encState encAliceKey))).prod aliceAnswer_polytime

def bobEntry (p : State × BobKey) : ℕ × Word :=
  (bobID p.2,bobAnswer p)
theorem bobEntry_polytime :
    ComputableInPolyTime bobEntry encBobRequest (encPair encNat encBits) :=
  (bobID_polytime.comp (snd encState encBobKey)).prod bobAnswer_polytime

end HaltingLCS.NativeCVYHonestAnswers

#print axioms HaltingLCS.NativeCVYHonestAnswers.aliceEntry_polytime
#print axioms HaltingLCS.NativeCVYHonestAnswers.bobEntry_polytime
#print axioms HaltingLCS.NativeCVYHonestAnswers.bobAnswer_input
