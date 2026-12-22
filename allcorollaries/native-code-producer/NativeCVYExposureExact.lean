import NativeCVYGeometryExact

/-! Numeric point codes emitted by each scalar CVY comparison agree
with the actual canonical field points. The lookup hypotheses below
are discharged by the ordered field/ambient and line-code identities
for the concrete geometry inventory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

namespace HaltingLCS.NativeCVYExposureExact

open Turing.MultiTapeTM
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY CanonicalVerifierLines LocalVerifierSampler Tuple
open HaltingLCS.NativeCVYLines (linePacket affineCode_exact)
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYExposureGeometry HaltingLCS.NativeCVYMoment
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeAffine

noncomputable section

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k d : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

def pointWord (a : Point (K M) d) : PointWords := List.ofFn (wire M ∘ a)

theorem affine_point_code (hLead : M.get (Fin.last k) = 1)
    (x v : Point (K M) d) (u : K M) :
    nativePointCode (affineParameter ((residueBoolWord M,pointWord M x,pointWord M v),wire M u)) =
      (pointLabel (label M) (x + u • v)).val := by
  let hm : (Modulus M).Monic := Fact.out
  let hd : (Modulus M).natDegree = k := Fact.out
  have h := affineCode_exact M hm hd hLead x v (residueEncode M hm hd u)
  rw [residueDecode_encode] at h
  exact h

theorem difference_exact (x y : Point (K M) d) :
    HaltingLCS.NativeCVYLines.pairDifference (pointWord M x,pointWord M y) = pointWord M (x-y) :=
  HaltingLCS.NativeCVYLines.pointDifference_exact M (Fact.out) (Fact.out) x y

theorem ordinary_point_code (hLead : M.get (Fin.last k) = 1)
    (p : LineEval) (l : Line (K M) d) (u : K M)
    (hM : p.1.1 = residueBoolWord M)
    (hU : p.2.2 = wire M u)
    (hX : p.1.2.2.getD (endpoints p).1 [] = pointWord M (CanonicalVerifierLines.base (label M) l))
    (hY : p.1.2.2.getD (endpoints p).2 [] =
      pointWord M ((pointLabel (label M)).symm (second (label M) l))) :
    nativePointCode (linePoint p) =
      (pointLabel (label M) (CanonicalVerifierLines.point (label M) l u)).val := by
  unfold linePoint
  dsimp only
  rw [hM,hU,hX,hY,difference_exact M]
  exact affine_point_code M hLead _ _ u

theorem pointed_point_code (hLead : M.get (Fin.last k) = 1) (p : PointedSample)
    (x v : Point (K M) d) (u : K M)
    (hM : (fieldParams p.1).2 = residueBoolWord M)
    (hX : (locations p.1).getD p.2.1.1 [] = pointWord M x)
    (hV : (outerSide p.1).2.getD p.2.1.2 [] = pointWord M v)
    (hU : scalarAt (p.1,p.2.2) = wire M u) :
    nativePointCode (pointedOuterPoint p) = (pointLabel (label M) (x + u • v)).val := by
  unfold pointedOuterPoint
  dsimp only
  rw [hM,hX,hV,hU]
  exact affine_point_code M hLead x v u

theorem hidden_point_code (hLead : M.get (Fin.last k) = 1) (p : ProbeSample)
    (t u : K M) (z : Point (K M) d)
    (hM : fieldParams p.1 = (k,residueBoolWord M))
    (hD : innerDim p.1 = d)
    (hT : scalarAt (p.1,p.2.1) = wire M t)
    (hZ : (innerSide p.1).2.getD p.2.2.1 [] = pointWord M z)
    (hU : scalarAt (p.1,p.2.2.2) = wire M u) :
    nativePointCode (hiddenProbePoint p) = (pointLabel (label M) (CVY.probePoint t z u)).val := by
  unfold hiddenProbePoint
  dsimp only
  rw [hT,hZ,hU,hM,hD,nativeMoment_exact]
  exact affine_point_code M hLead (CVY.momentPoint d t) z u

end

end HaltingLCS.NativeCVYExposureExact

#print axioms HaltingLCS.NativeCVYExposureExact.ordinary_point_code
#print axioms HaltingLCS.NativeCVYExposureExact.pointed_point_code
#print axioms HaltingLCS.NativeCVYExposureExact.hidden_point_code
