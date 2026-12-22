import NativeActualAllRootEvidence
import NativeWeightedPresentationEndpoint

/-! Manuscript endpoints on the explicit, occurrence-preserving output. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace HaltingLCS.NativeHaltingLCSSpecification

open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord)

theorem theorem_1_1 : ∃ f : RawInput → List FinalWord, Correct f :=
  exists_compiler_of_runtimeEvidence (fun eq es p => NativeActualAllRootEvidence.runtimeEvidence eq es p)

noncomputable def verifiedEvidence (p : RawInput) :
    RuntimeEvidence (Fintype.equivFin BinaryPairedPrefix.States)
      (Fintype.equivFin BinaryUniversalPrefix.Tape) p :=
  NativeActualAllRootEvidence.runtimeEvidence
    (Fintype.equivFin BinaryPairedPrefix.States) (Fintype.equivFin BinaryUniversalPrefix.Tape) p

theorem weighted_presentation_verified : WeightedPresentationSpec verifiedEvidence :=
  weighted_presentation_of_evidence verifiedEvidence

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.theorem_1_1
#print axioms HaltingLCS.NativeHaltingLCSSpecification.weighted_presentation_verified
