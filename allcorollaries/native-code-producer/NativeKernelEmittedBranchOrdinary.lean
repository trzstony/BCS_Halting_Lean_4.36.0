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

theorem lineCore_exact (budget key : ℕ) (mass : Fraction) (l : L) :
    lineCore (raw S mat budget key mass (.inl l)) = NativeKernelOrdinarySlotsExact.nativeInput M n l := by
  unfold lineCore NativeKernelOrdinarySlotsExact.nativeInput
  change (((n,k),d),NativeKernelCurveInputs.modulus n,NativeKernelCurveInputs.fieldWords n,
    NativeCVYLines.canonicalPair M S.monic S.degree l) = _
  rw [NativeKernelCurveInputsExact.modulus_exact S,rawFields (n := n)]

theorem ordinary_names (budget key : ℕ) (mass : Fraction) (l : L) :
    (emitted S mat budget key mass (.inl l)).2.2.1 =
      List.ofFn (fun i : Fin (2^k*2^k) =>
        let v := (lineSlots M l).symm i
        (nameEquiv M n d (.inr (v.1.val,v.2))).val) := by
  change NativeKernelOrdinarySlots.slots (lineCore (raw S mat budget key mass (.inl l))) = _
  rw [lineCore_exact S mat]
  exact NativeKernelCurveSlotFidelity.ordinaryIndexed M n l (lead S)

theorem ordinary_legal (budget key : ℕ) (mass : Fraction) (l : L) :
    rowSpace (NativeKernelLineTable.kernelMatrix n).length
      (computeView (emitted S mat budget key mass (.inl l))).2.2.2.1 =
      orderedSpace (NativeKernelBranchImages.canonicalOrdinary S l)
        (legal (D).nodes (D).checkSpace (D).linkNode (honestDegree h m) (D).encode (D).lambda lineCoord
          (.inl l : R)) := by
  change rowSpace (NativeKernelLineTable.kernelMatrix n).length
    (NativeKernelBranchImages.ordinaryBasis n) = _
  exact NativeKernelBranchImages.ordinaryBasis_span_actual S mat l

end
end HaltingLCS.NativeKernelEmittedBranchFidelity

#print axioms HaltingLCS.NativeKernelEmittedBranchFidelity.lineCore_exact
#print axioms HaltingLCS.NativeKernelEmittedBranchFidelity.ordinary_names
#print axioms HaltingLCS.NativeKernelEmittedBranchFidelity.ordinary_legal
