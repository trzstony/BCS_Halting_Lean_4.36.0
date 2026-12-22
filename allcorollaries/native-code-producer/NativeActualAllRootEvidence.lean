import NativeActualPairedProjectionJoin
import NativeActualPairedReadyProjection

set_option autoImplicit false
namespace HaltingLCS.NativeActualAllRootEvidence

open NativeActualRootPackets (RawInput)
open NativeActualPairedModels (rootModel)
open NativeActualPairedProjectionJoin (actualEvidence)
open NativeHaltingLCSSpecification (RuntimeEvidence)

noncomputable section
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)

def runtimeEvidence : RuntimeEvidence eq es p :=
  actualEvidence eq es p (rootModel eq es p) (ready eq es p)

end
end HaltingLCS.NativeActualAllRootEvidence

#print axioms HaltingLCS.NativeActualAllRootEvidence.runtimeEvidence
