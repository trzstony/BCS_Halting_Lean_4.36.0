import NativeActualPairedPacketPayload
import NativeReadyFourierOccurrences
import NativeFourierOccurrenceTransport

/-! The runtime and the registered root packets are definitionally the
same up to their checked payload equality; scope data stays fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace HaltingLCS.NativeActualPairedOccurrences

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeActualRootPackets (RawInput)
open NativeActualPairedInputs (rootInput)
open NativeActualPairedCoordinates (root_packet_payload)
open NativeActualPairedRootCode (pairedRootPacket FourierOccurrences packetLabels packetGenEquiv
  transportOccurrences transportOccurrences_completed packetGenEquiv_raw)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open LiteralTests (Root)
open NativeCompleteHonestCatalogue (data emit)
open NativeCVYOccurrenceLaw (mass)
open NativeCodeFourierTickets (forTable)
open NativeGeneralComparison (Cover)
open NativeRootKernelChecks (compileInput)

noncomputable section
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)
variable (q : Root manuscriptRank manuscriptRank_gt)

local notation "X₀" => rootInput eq es p q
local notation "P₀" => pairedRootPacket eq es p q
local notation "ps" => NativeKernelCompletePacketRuntime.packets (compileInput X₀)
local notation "X" => data X₀

abbrev shapedPacket : NativeCodeJoinedEmitter.RootPacket := NativeReadyFourierOccurrences.packet (P₀).1 X ps

theorem packet_eq : (P₀) = shapedPacket eq es p q := by
  apply Prod.ext rfl
  exact root_packet_payload eq es p q

def occurrences (d : Fin (emit X).1.length)
    (hE : Nonempty (ExtraIndex (packetLabels (shapedPacket eq es p q))))
    (hCover : ∀ t ∈ ps, Cover X t)
    (hPos : ∀ t ∈ ps, 0 < NativeRootMassArithmetic.value t.2.2.2)
    (hTotal : ((forTable ps).map (fun t => mass t.2)).sum = 1) :
    FourierOccurrences P₀ :=
  transportOccurrences (packet_eq eq es p q).symm
    (NativeReadyFourierOccurrences.occurrences (P₀).1 X ps d hE hCover hPos hTotal)

def occurrenceGen :
    Generator (packetLabels P₀) ≃ Generator (packetLabels (shapedPacket eq es p q)) :=
  (packetGenEquiv (packet_eq eq es p q).symm).symm

theorem occurrenceGen_raw (a : Generator (packetLabels P₀)) :
    NativeCodeExtras.genOf (shapedPacket eq es p q).2.2.1 (occurrenceGen eq es p q a) =
      NativeCodeExtras.genOf (P₀).2.2.1 a :=
  (packetGenEquiv_raw (packet_eq eq es p q).symm (occurrenceGen eq es p q a)).symm.trans
    (congrArg (NativeCodeExtras.genOf (P₀).2.2.1)
      ((packetGenEquiv (packet_eq eq es p q).symm).apply_symm_apply a))

attribute [local irreducible] NativeActualPairedRootCode.pairedRootPacket rootInput
  NativeCompleteHonestCatalogue.data NativeCompleteHonestCatalogue.emit
  NativeReadyFourierOccurrences.packet NativeKernelCompletePacketRuntime.packets
  NativeRootKernelChecks.compileInput

theorem occurrenceGen_completed (d : Fin (emit X).1.length)
    (hE : Nonempty (ExtraIndex (packetLabels (shapedPacket eq es p q))))
    (hCover : ∀ t ∈ ps, Cover X t)
    (hPos : ∀ t ∈ ps, 0 < NativeRootMassArithmetic.value t.2.2.2)
    (hTotal : ((forTable ps).map (fun t => mass t.2)).sum = 1) :
    (occurrences eq es p q d hE hCover hPos hTotal).completed P₀ =
      ((NativeReadyFourierOccurrences.occurrences (P₀).1 X ps d hE hCover hPos hTotal).completed
        (shapedPacket eq es p q)).map
          (List.map (fun a => ((occurrenceGen eq es p q).symm a.1,a.2))) :=
  transportOccurrences_completed (packet_eq eq es p q).symm _

end
end HaltingLCS.NativeActualPairedOccurrences

#print axioms HaltingLCS.NativeActualPairedOccurrences.occurrences
#print axioms HaltingLCS.NativeActualPairedOccurrences.occurrenceGen_raw
#print axioms HaltingLCS.NativeActualPairedOccurrences.occurrenceGen_completed
