import NativeKernelEmittedBranchCommon
import NativeKernelViews
import NativeKernelDrawFaithful
import NativeKernelCurveSpecialization
import NativeKernelCurveSlotFidelity
import NativeKernelBranchImages

/-! Pair one actual arithmetic draw with its ordered slots and computed
legal image. The draw label, slot list, and coefficient matrix all come
from the executable producer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
namespace HaltingLCS.NativeKernelEmittedBranchFidelity

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple
open HaltingLCSKernelSampler HaltingLCSKernelCurveCorrection
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeConcreteViewLabels HaltingLCS.NativeKernelCurveSpecialization
open HaltingLCS.NativeKernelBranchImagesCore
open HaltingLCS.NativeKernelDrawFaithful (expose radix)
open HaltingLCS.NativeKernelViews (lineCore noiseDraw partialCore)
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeBinarySelection (rowSpace)
open HaltingLCS.NativeLegalViewPackets (CoefficientView computeView)
open ProjectionPCPFieldBitNativeCodec

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n) (mat : List Row)
local notation "k" => fieldWidth (kernelTarget n)
local notation "m" => Chosen.gridDimension n
local notation "h" => Chosen.gridSide n
local notation "d" => ((m+m)+1)
local notation "M" => S.modulus
local notation "F" => K M
local notation "D" => actual S mat
local notation "R" => Query F (Pt F (m+m)) d n
local notation "L" => LocalVerifierSampler.Line F d
local notation "p" => partialNodeCount h m

local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = k) := ⟨S.degree⟩

attribute [local irreducible] NativeKernelOrdinarySlots.slots NativeKernelCurveSlots.proofSlots
  NativeKernelCurveSlots.linkSlots NativeKernelPartialMatrix.constraintMatrix
  NativeLegalLinearImage.imageBasis NativeKernelLineTable.kernelMatrix
  NativeKernelBranchRows.partialReadout NativeKernelLinkTable.kernelLinkMatrix

theorem partialCore_exact (budget key : ℕ) (mass : Fraction) (z : Pt F (m+m)) (w : Pt F d) :
    partialCore (raw S mat budget key mass (.inr (.inl (z,w)))) =
      NativeKernelPartialMatrix.fromActual S mat z (NativeKernelBranchRows.partialDegree n) := by
  change (((k,NativeKernelCurveInputs.modulus n),n,h,m,mat,
    NativeKernelCurveInputs.partialPoint (n,radix S z)),NativeKernelBranchRows.partialDegree n) = _
  rw [NativeKernelCurveInputsExact.modulus_exact S,radix_exact S]
  unfold NativeKernelPartialMatrix.fromActual NativeKernelPaddedInterpolation.fromActual
  change (((k,residueBoolWord M),n,h,m,mat,NativeKernelBitNames.uncode ((k,m+m),rawCode S z)),
    NativeKernelBranchRows.partialDegree n) = _
  rw [rawCode,NativeKernelBitNames.uncode_exact]
  rfl

theorem partial_names (budget key : ℕ) (mass : Fraction) (i j : Pt F m) (w : Pt F d) :
    (emitted S mat budget key mass (.inr (.inl (Fin.addCases i j,w)))).2.2.1 =
      List.ofFn (fun a : Fin ((2^k-p)*2^k) =>
        let v := (NativeKernelBranchImages.partialSlots S mat).symm a
        (nameEquiv M n d (.inr (ProjectionPCPCurves.point (D).nodes
          ((D).pointList (Fin.addCases i j)) w v.1.val,v.2))).val) := by
  change NativeKernelCurveSlots.proofSlots (NativeKernelCurveInputs.curveInput false
    (n,radix S (Fin.addCases i j),radix S w)) = _
  rw [radix_exact S,radix_exact S,partialInput S mat]
  have hgeo := @NativeKernelCurveSlotFidelity.puncturedProof k d p M _ _ _ n (NativeKernelResources.budget n)
    ((D).pointList (Fin.addCases i j)) w (fieldWidth_pos _) (scalarRoom (n := n))
    (lead S) (NativeKernelBranchImages.partialRoom S mat)
  exact hgeo

theorem partial_names_all (budget key : ℕ) (mass : Fraction) (z : Pt F (m+m)) (w : Pt F d) :
    (emitted S mat budget key mass (.inr (.inl (z,w)))).2.2.1 =
      List.ofFn (fun a : Fin ((2^k-p)*2^k) =>
        let v := (NativeKernelBranchImages.partialSlots S mat).symm a
        (nameEquiv M n d (.inr (ProjectionPCPCurves.point (D).nodes
          ((D).pointList z) w v.1.val,v.2))).val) := by
  have hz : Fin.addCases (fun i => z (i.castAdd m)) (fun j => z (j.natAdd m)) = z :=
    funext (Fin.addCases_castAdd_natAdd z)
  simpa only [hz] using partial_names S mat budget key mass
    (fun i => z (i.castAdd m)) (fun j => z (j.natAdd m)) w

theorem partial_legal (budget key : ℕ) (mass : Fraction) (z : Pt F (m+m)) (w : Pt F d) :
    rowSpace (NativeKernelBranchRows.partialReadout n).length
      (computeView (emitted S mat budget key mass (.inr (.inl (z,w))))).2.2.2.1 =
      orderedSpace (NativeKernelBranchImages.canonicalPartial S mat)
        (legal (D).nodes (D).checkSpace (D).linkNode (honestDegree h m) (D).encode (D).lambda lineCoord
          (.inr (.inl (z,w)) : R)) := by
  change rowSpace _ (NativeLegalLinearImage.imageBasis
    (NativeKernelBranchImages.width n (NativeKernelBranchRows.partialDegree n),
      NativeKernelPartialMatrix.constraintMatrix (partialCore (raw S mat budget key mass (.inr (.inl (z,w))))),
      NativeKernelBranchRows.partialReadout n)) = _
  rw [partialCore_exact S mat]
  exact NativeKernelBranchImages.partialBasis_span S mat z

end
end HaltingLCS.NativeKernelEmittedBranchFidelity

#print axioms HaltingLCS.NativeKernelEmittedBranchFidelity.partialCore_exact
#print axioms HaltingLCS.NativeKernelEmittedBranchFidelity.partial_names
#print axioms HaltingLCS.NativeKernelEmittedBranchFidelity.partial_names_all
#print axioms HaltingLCS.NativeKernelEmittedBranchFidelity.partial_legal
