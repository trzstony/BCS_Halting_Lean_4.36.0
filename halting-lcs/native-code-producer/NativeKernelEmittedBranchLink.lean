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

attribute [local irreducible] NativeKernelCurveSlots.actual NativeConcreteKernelSetup.actual
  NativeKernelBranchRows.linkSlots NativeConcreteViewLabels.nameEquiv ProjectionPCPCurves.point

theorem link_names (budget key : ℕ) (mass : Fraction) (i : Fin n) (w : Pt F d) :
    (emitted S mat budget key mass (.inr (.inr (i,w)))).2.2.1 =
      List.ofFn (fun a : Fin (((2^k-1)*2^k)+((2^k-1)*2^k)) =>
        match (NativeKernelBranchRows.linkSlots M (NativeKernelBranchImages.HasOne S)).symm a with
        | .inl v => (nameEquiv M n d (.inr (ProjectionPCPCurves.point
            (firstLabels M (NativeKernelBranchImages.HasOne S))
            (fun _ => (D).inputLocation i) w v.1.val,v.2))).val
        | .inr _ => (nameEquiv M n d (.inl i)).val) := by
  change NativeKernelCurveSlots.linkSlots
    (NativeKernelCurveInputs.curveInput true (n,i.val,radix S w),i.val) = _
  rw [radix_exact S,linkInput S mat]
  have hgeo := @NativeKernelCurveSlotFidelity.linkFull k d M _ _ _ n (NativeKernelResources.budget n)
    ((D).inputLocation i) w i (fieldWidth_pos _) (scalarRoom (n := n))
    (lead S) (NativeKernelBranchImages.HasOne S)
  refine hgeo.trans ?_
  apply congrArg List.ofFn
  funext a
  cases he : (NativeKernelBranchRows.linkSlots M (NativeKernelBranchImages.HasOne S)).symm a <;> rfl

attribute [local semireducible] NativeConcreteKernelSetup.actual

theorem link_legal (budget key : ℕ) (mass : Fraction) (i : Fin n) (w : Pt F d) :
    rowSpace (NativeKernelLinkTable.kernelLinkMatrix n).length
      (computeView (emitted S mat budget key mass (.inr (.inr (i,w))))).2.2.2.1 =
      orderedSpace (NativeKernelBranchImages.canonicalLink S)
        (legalLink (firstLabels M (NativeKernelBranchImages.HasOne S))
          (D).encode (D).lambda 0 (honestDegree h m)) := by
  change rowSpace (NativeKernelLinkTable.kernelLinkMatrix n).length
    (NativeKernelBranchImages.linkBasis n) = _
  exact NativeKernelBranchImages.linkBasis_span S

end
end HaltingLCS.NativeKernelEmittedBranchFidelity

#print axioms HaltingLCS.NativeKernelEmittedBranchFidelity.link_names
#print axioms HaltingLCS.NativeKernelEmittedBranchFidelity.link_legal
