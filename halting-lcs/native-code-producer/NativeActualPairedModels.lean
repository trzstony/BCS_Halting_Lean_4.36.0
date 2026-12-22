import NativeActualPairedCoordinates
import NativeActualRootSelectedModel

/-! Install the comparison model chosen from each actual verifier root.
The finite choice certificates do not participate in executing the
polynomial-time compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace HaltingLCS.NativeActualPairedModels

open Papers.LowTotalDegree.BCSHalting
open NativeActualRootPackets (RawInput)
open NativeBasisParametricJoint NativeHaltingLCSSpecification
open NativeActualPairedInputs NativeActualPairedCoordinates
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open LiteralTests (Root)

noncomputable section

variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)
variable (q : Root manuscriptRank manuscriptRank_gt)

def rootModel :=
  NativeActualRootSelectedModel.model (rootInput eq es p q) (fractions eq es p q)
    (μroot eq es p q) (fractions_exact eq es p q) (fractions_mass eq es p q)
    (labels_pos eq es p q) (label_width eq es p q)
    (fun j => (fraction_pos eq es p q j).1) (fun j => (fraction_pos eq es p q j).2)

def models : PairedModels eq es p :=
  fun q => install eq es p q (rootModel eq es p q)

end
end HaltingLCS.NativeActualPairedModels

#print axioms HaltingLCS.NativeActualPairedModels.models
#print axioms HaltingLCS.NativeActualPairedModels.rootModel
