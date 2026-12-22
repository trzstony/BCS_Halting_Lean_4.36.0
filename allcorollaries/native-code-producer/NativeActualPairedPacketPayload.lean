import NativeActualPairedInputs
import NativeActualPairedRootCode

/-! The physical code labels and registry labels are the same bit rows,
in the same order. Only the proofs attached to their indices differ. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace HaltingLCS.NativeActualPairedCoordinates

open Papers.LowTotalDegree.BCSHalting
open NativeActualRootPackets (RawInput register register_spec tiles)
open NativeBasisParametricJoint NativeHaltingLCSSpecification NativeActualPairedInputs
open NativeActualRootHonestLinear (ambientWidth label ambientWidth_exact)
open NativeRootKernelChecks (labels)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open LiteralTests (Root)

noncomputable section
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)
variable (q : Root manuscriptRank manuscriptRank_gt)

local notation "D₀" => rowPairRegistry (pairedRowRegistry eq es p)
local notation "X₀" => rootInput eq es p q

theorem root_packet_payload :
    (NativeActualPairedRootCode.pairedRootPacket eq es p q).2 =
      ((NativeCompleteHonestCatalogue.catalogue X₀).1,
        (NativeCompleteHonestCatalogue.catalogue X₀).2,
          NativeKernelCompletePacketRuntime.packets (NativeRootKernelChecks.compileInput X₀)) := by
  unfold NativeActualPairedRootCode.pairedRootPacket NativeRootPacketWiring.packet rootInput
  rfl

attribute [local irreducible] NativeActualPairedRootCode.pairedRootPacket
  NativeCompleteHonestCatalogue.catalogue NativeCodeScopedTags.identify rootInput

theorem root_identify_eq (tag : NativeCodeFourierWords.Name) :
    NativeCodeScopedTags.identify
      ((NativeActualPairedRootCode.pairedRootPacket eq es p q).2.1,tag) =
    NativeCodeScopedTags.identify ((NativeCompleteHonestCatalogue.catalogue X₀).1,tag) :=
  congrArg
    (fun a : NativeCodeScopedTags.Catalogue × NativeCodeExtras.Input ×
      List NativeCodeFourierTickets.Packet => NativeCodeScopedTags.identify (a.1,tag))
    (root_packet_payload eq es p q)

end
end HaltingLCS.NativeActualPairedCoordinates

#print axioms HaltingLCS.NativeActualPairedCoordinates.root_packet_payload

#print axioms HaltingLCS.NativeActualPairedCoordinates.root_identify_eq
