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

def raw (budget key : ℕ) (mass : Fraction) (q : R) : NativeKernelViews.Input :=
  ((budget,n,mat),(expose S q,mass),key)

def emitted (budget key : ℕ) (mass : Fraction) (q : R) : CoefficientView :=
  NativeKernelViews.view (raw S mat budget key mass q)

theorem radix_exact {s : ℕ} (z : Pt F s) : radix S z = rawCode S z :=
  (NativeKernelBitNames.point_code M z).symm

theorem lead : S.modulus.get (Fin.last k) = 1 := NativeKernelDrawSemantics.lead S

theorem scalarRoom : 2^k ≤ nativeLayoutFieldBudget (NativeKernelResources.budget n) :=
  NativeKernelResources.scalar_admits_native (n,true)

end
end HaltingLCS.NativeKernelEmittedBranchFidelity

#print axioms HaltingLCS.NativeKernelEmittedBranchFidelity.radix_exact
#print axioms HaltingLCS.NativeKernelEmittedBranchFidelity.lead
#print axioms HaltingLCS.NativeKernelEmittedBranchFidelity.scalarRoom
