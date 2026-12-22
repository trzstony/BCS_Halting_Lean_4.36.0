import NativeActualJoinedInput
import NativeNumericJoinEvidence
import NativeRuntimeToHaltingLCS

/-! The final use of the registry. Once the exact root packets have been
joined to the five literal families, the computed register-level
certificate is transported to the paired machine source without
rebuilding any output word, marker or occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeHaltingLCSSpecification

open HaltingLCS.NativeActualRootPackets
open HaltingLCS.NativeBasisParametricJoint
open HaltingLCS.NativeCodeScopedTags (Name)
open HaltingLCS.NativeCodeWeightedJoin (assemble assemble_marker renameWord)
open HaltingLCS.NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)

noncomputable section

variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns)

abbrev actualJoinedInput (p : RawInput) :=
  joinFromRegister NativeKernelCompletePacketRuntime.packets NativeCompleteHonestCatalogue.catalogue
    (registryInput (countedPrefix eq es p))

theorem outputData_eq_assemble (p : RawInput) :
    outputData eq es p = assemble (actualJoinedInput eq es p) := by
  unfold outputData
  exact fromPaired_joinFromRegister eq es _ _ p

attribute [local irreducible] outputData joinFromRegister tiles marks

def runtimeEvidence_of_components (p : RawInput)
    (A : NativeLiteralLaw (tiles eq es p) manuscriptRank manuscriptRank_gt (marks eq es p))
    (e : JointName A.registry ↪ Name)
    (components : NumericComponents A e (actualJoinedInput eq es p))
    (hMark : renameWord e (nativeMarker A) = (actualJoinedInput eq es p).2.2) :
    RuntimeEvidence eq es p := by
  refine ⟨A,e,?_,?_⟩
  · rw [outputData_eq_assemble]
    exact assembleNumericEvidence A e (actualJoinedInput eq es p) components
  · rw [outputData_eq_assemble, assemble_marker]
    exact hMark

end
end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.outputData_eq_assemble
#print axioms HaltingLCS.NativeHaltingLCSSpecification.runtimeEvidence_of_components
