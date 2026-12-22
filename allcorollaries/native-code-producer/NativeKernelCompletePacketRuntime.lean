import NativeKernelPacketTable
import NativeCVYDensePackets

/-! Closed native packet runtime, from the input binary check matrix and
explicit rational bit law. The remaining semantic replay must identify
this computed list with the exact theoretical test and answer laws. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
namespace HaltingLCS.NativeKernelCompletePacketRuntime

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeKernelPacketTable
open HaltingLCS.NativeCodeFourierTickets (Packet encPacket)

abbrev denseCVY : CVYInput → List Packet :=
  NativeCVYDensePackets.densePackets

theorem denseCVY_polytime : ComputableInPolyTime denseCVY encCVYInput (encList encPacket) :=
  NativeCVYDensePackets.densePackets_polytime

def packets : Input → List Packet :=
  combine (fun i => NativeCVYPackets.bobID (.inr (.inr i))) denseCVY ∘ prepare

theorem packets_polytime : ComputableInPolyTime packets encInput (encList encPacket) :=
  producer_polytime NativeCVYPackets.bobBitID_polytime denseCVY_polytime

end HaltingLCS.NativeKernelCompletePacketRuntime

#print axioms HaltingLCS.NativeKernelCompletePacketRuntime.packets_polytime
