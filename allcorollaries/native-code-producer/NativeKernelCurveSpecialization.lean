import NativeKernelCurveInputsExact
import NativeConcreteKernelOrder

/-! Specialize the generic native curve input to the exact ordered
partial-identity and input-link curves of the concrete verifier. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
namespace HaltingLCS.NativeKernelCurveSpecialization

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple
open HaltingLCSKernelSampler
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeKernelBitNames
open HaltingLCS.NativeKernelCurveInputs HaltingLCS.NativeKernelCurveInputsExact
open HaltingLCS.NativeKernelLineTable (fieldOrderList_wire)
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativePointCode

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n) (mat : List (List Bool))
local notation "k" => fieldWidth (kernelTarget n)
local notation "m" => Chosen.gridDimension n
local notation "d" => ((m+m)+1)
local notation "M" => S.modulus
local notation "F" => K M
local notation "D" => actual S mat

local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = k) := ⟨S.degree⟩

def rawCode {a : ℕ} (z : Pt F a) : ℕ := nativePointCode (pointWord M z)

theorem rawPoint_exact (i j : Pt F m) :
    partialPoint (n,rawCode S (Fin.addCases i j)) = pointWord M (Fin.addCases i j) :=
  uncode_exact M _

theorem noise_exact (a : ℕ) (w : Pt F d) :
    noise (n,a,rawCode S w) = pointWord M w := uncode_exact M _

theorem rawFields :
    fieldWords n = Cslib.BitString.enumList k := by
  rw [fieldWords,kernelFieldSetup,fieldSetup_alphabet_exact]

theorem partial_values_exact (i j : Pt F m) :
    partialValues (n,rawCode S (Fin.addCases i j)) =
      List.ofFn (fun q => pointWord M ((D).pointList (Fin.addCases i j) q)) := by
  unfold partialValues rawCode
  change NativePartialNodes.nodes (partialNodeInput (n,splitCode S (Fin.addCases i j))) = _
  rw [partialNodeInput_exact S mat i j]
  exact NativeConcreteKernelOrder.actual_point_list M n mat (fieldWidth_pos _)
    (exact_room S) i j

theorem partialInput (i j : Pt F m) (w : Pt F d) :
    curveInput false (n,rawCode S (Fin.addCases i j),rawCode S w) =
      NativeKernelCurveSlots.actual M n (NativeKernelResources.budget n)
        ((D).pointList (Fin.addCases i j)) w := by
  unfold curveInput NativeKernelCurveSlots.actual
  simp only [Bool.false_eq_true,ite_false]
  rw [modulus_exact S,rawFields,partial_values_exact S mat i j,noise_exact S]
  rfl

theorem linkInput (i : Fin n) (w : Pt F d) :
    curveInput true (n,i.val,rawCode S w) =
      NativeKernelCurveSlots.actual M n (NativeKernelResources.budget n)
        (fun _ : Fin 1 => (D).inputLocation i) w := by
  unfold curveInput NativeKernelCurveSlots.actual linkValues
  simp only [ite_true]
  rw [modulus_exact S,rawFields,linkLocation_exact S mat i,noise_exact S]
  rw [List.ofFn_succ]
  rfl

end
end HaltingLCS.NativeKernelCurveSpecialization

#print axioms HaltingLCS.NativeKernelCurveSpecialization.partialInput
#print axioms HaltingLCS.NativeKernelCurveSpecialization.linkInput
