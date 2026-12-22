import NativeCVYPackets
import NativeCVYPrepared

/-! Native CVY packet production from the input size, the original
ordered locations, and the pointed input occurrences. The field,
geometric lists, masks, test weights and comparison maps are produced
inside the machine. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true

namespace HaltingLCS.NativeCVYPacketProducer

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCVYInventory HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYPackets
open HaltingLCS.NativeCVYDrawOccurrences (PointMass encPointMass Occurrence encOccurrence)
open HaltingLCS.NativeCodeFourierTickets (Packet encPacket)

open HaltingLCS.NativeCVYPrepared

attribute [local irreducible] packetFor prepare preparedDraws


def preparedPackets (p : Prepared) : List Packet :=
  (preparedDraws p).map (fun r => packetFor (p.1,r))

theorem preparedPackets_polytime : ComputableInPolyTime preparedPackets encPrepared (encList encPacket) := by
  let e : (Prepared × Occurrence) ↪ List Bool := encPair encPrepared encOccurrence
  let h : ComputableInPolyTime (Prod.fst : Prepared × Occurrence → Prepared) e encPrepared :=
    fst encPrepared encOccurrence
  let r : ComputableInPolyTime (Prod.snd : Prepared × Occurrence → Occurrence) e encOccurrence :=
    snd encPrepared encOccurrence
  let p : ComputableInPolyTime (fun x : Prepared × Occurrence => x.1.1) e
      (encPair encGeom encUnary) := h.fst'
  let er : ComputableInPolyTime (fun x : Prepared × Occurrence => (x.1.1,x.2)) e encPacketInput :=
    p.prod r
  let f : ComputableInPolyTime (fun x : Prepared × Occurrence => packetFor (x.1.1,x.2)) e encPacket :=
    packetFor_polytime.comp er
  exact mapWithInput preparedDraws_polytime f

#print axioms preparedPackets_polytime

def indexedDraws : Input → List Occurrence := preparedDraws ∘ prepare
def nativePackets : Input → List Packet := preparedPackets ∘ prepare

theorem indexedDraws_polytime : ComputableInPolyTime indexedDraws inputEncoding (encList encOccurrence) :=
  preparedDraws_polytime.comp prepare_polytime

theorem nativePackets_polytime : ComputableInPolyTime nativePackets inputEncoding (encList encPacket) :=
  preparedPackets_polytime.comp prepare_polytime

theorem packetCount_exact (p : Input) : (nativePackets p).length = (indexedDraws p).length := by
  simp [nativePackets,indexedDraws,preparedPackets]

theorem packetMasses_exact (p : Input) :
    (nativePackets p).map (fun r => r.2.2.2) = (indexedDraws p).map Prod.snd := by
  simp only [nativePackets,indexedDraws,Function.comp_apply,preparedPackets,List.map_map]
  apply List.map_congr_left
  intro q _
  exact packetFor_exact_mass ((prepare p).1,q)

end HaltingLCS.NativeCVYPacketProducer

#print axioms HaltingLCS.NativeCVYPacketProducer.nativePackets_polytime
#print axioms HaltingLCS.NativeCVYPacketProducer.packetMasses_exact
