import NativeKernelHonestProofCore
import NativeKernelHonestSlices

/-! All actual pieces composed. The input supplies the raw binary matrix
and codeword, one point (with tag), and the original field mask. No
evaluated slice, interpolant or proof answer is supplied. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace HaltingLCS.NativeKernelHonestProof

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open Tuple CVY HaltingLCSKernelSampler HaltingLCSCodeView
open HaltingLCS.NativeKernelHonestSlices
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeBinarySelection
open HaltingLCS.NativeCoefficientRows
open ProjectionPCPFieldBitNativeCodec

abbrev NamedInput := NativeKernelHonestProofCore.NamedInput
abbrev namedEncoding := NativeKernelHonestProofCore.namedEncoding

def namedProofWord : NamedInput → List Bool :=
  NativeKernelHonestProofCore.namedProofWord honestSliceWords

def namedProofBit : NamedInput → Bool :=
  NativeKernelHonestProofCore.namedProofBit honestSliceWords

theorem namedProofWord_polytime : ComputableInPolyTime namedProofWord namedEncoding encBits :=
  NativeKernelHonestProofCore.namedProofWord_polytime _ honestSliceWords_polytime

theorem namedProofBit_polytime : ComputableInPolyTime namedProofBit namedEncoding encBool :=
  NativeKernelHonestProofCore.namedProofBit_polytime _ honestSliceWords_polytime

noncomputable section

local notation "Bit" => ZMod 2
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n) (mat : List Row) (bits : Row)
local notation "k₀" => fieldWidth (kernelTarget n)
local notation "m₀" => Chosen.gridDimension n
local notation "Q" => K S.modulus
local notation "D₀" => actual S mat

local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

abbrev forName (z : Pt Q ((m₀+m₀)+1)) (mask : Q) : NamedInput :=
  NativeKernelHonestProofCore.forName S mat bits z mask

abbrev honestValue (z : Pt Q ((m₀+m₀)+1)) : Q :=
  NativeKernelHonestProofCore.honestValue S mat bits z

private theorem sliceFidelity (hn : 0 < n) :
    NativeKernelHonestProofCore.SliceExact honestSliceWords S mat bits := by
  intro u v
  simpa only [NativeKernelHonestTag.actualSlices,Function.comp_def] using
    honestSliceWords_complete S mat bits hn u v

/-- At every named point, the native word is the exact residue value of the
actual honest polynomial. The binary readout is proved separately. -/
theorem namedProofWord_exact (hn : 0 < n) (z : Pt Q ((m₀+m₀)+1)) (mask : Q) :
    namedProofWord (forName S mat bits z mask) = wire S.modulus (honestValue S mat bits z) :=
  NativeKernelHonestProofCore.namedProofWord_exact _ S mat bits (sliceFidelity S mat bits hn) z mask

theorem namedProofBit_exact (hn : 0 < n) (z : Pt Q ((m₀+m₀)+1)) (mask : Q) :
    namedProofBit (forName S mat bits z mask) =
      binaryRead (typedProof ((D₀).honestTable (rowVec n bits)) z mask) :=
  NativeKernelHonestProofCore.namedProofBit_exact _ S mat bits (sliceFidelity S mat bits hn) z mask

end
end HaltingLCS.NativeKernelHonestProof

#print axioms HaltingLCS.NativeKernelHonestProof.namedProofBit_polytime
#print axioms HaltingLCS.NativeKernelHonestProof.namedProofBit_exact
#print axioms HaltingLCS.NativeKernelHonestProof.namedProofWord_polytime
#print axioms HaltingLCS.NativeKernelHonestProof.namedProofWord_exact
