import NativeCVYHonestState

set_option autoImplicit false
namespace HaltingLCS.NativeCVYHonestAnswers

open Turing.MultiTapeTM
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple
open HaltingLCS.NativeCVYPackets HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDrawOccurrences (Outer)
open ProjectionPCPFieldBitNativePointCode
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeAffine
open HaltingLCS.NativeConcreteKernel
open NativeKernelPaddedInterpolation (Word Words)
open scoped BigOperators

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq
local notation "Bit" => ZMod 2
open NativeCVYHonestState NativeCVYLines
variable {n : ℕ} (S : NativeCVYGeometryExact.Selected n)
local notation "E" => K S.modulus
local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = manuscriptFieldBits n) := ⟨S.degree⟩

def gridPolynomial (bits : Word) : MvPolynomial (Fin (bitOuterDim n)) E :=
  bitGridInterpolation (firstLabels S.modulus (NativeCVYDenseLocations.grid_room S.modulus))
    (concreteGridLabels n) (HaltingLCS.NativeBinarySelection.rowVec n bits)



end
end HaltingLCS.NativeCVYHonestAnswers
