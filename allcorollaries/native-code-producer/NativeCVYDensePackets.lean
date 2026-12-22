import NativeCVYPacketProducer
import NativeCVYDenseLocations

/-! Run the manuscript packet producer using the canonical dense input
locations, without exposing the raw runtime geometry at its boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HaltingLCS.NativeCVYDensePackets

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCVYInventory HaltingLCS.NativeCVYPrepared
open HaltingLCS.NativeCVYPacketProducer HaltingLCS.NativeCVYDenseLocations
open HaltingLCS.NativeCVYDrawOccurrences (PointMass encPointMass Occurrence encOccurrence)
open HaltingLCS.NativeCodeFourierTickets (Packet encPacket)

abbrev DenseInput := ℕ × List PointMass
def encDense : DenseInput ↪ List Bool := encPair encUnary (encList encPointMass)

def withLocations (p : DenseInput) : Input := ((p.1,nativeLocations p.1),p.2)

theorem withLocations_polytime : ComputableInPolyTime withLocations encDense inputEncoding := by
  let n : ComputableInPolyTime (Prod.fst : DenseInput → ℕ) encDense encUnary := fst encUnary (encList encPointMass)
  let w : ComputableInPolyTime (Prod.snd : DenseInput → List PointMass) encDense (encList encPointMass) :=
    snd encUnary (encList encPointMass)
  exact (n.prod (nativeLocations_polytime.comp n)).prod w

def denseIndexedDraws : DenseInput → List Occurrence := indexedDraws ∘ withLocations

def densePackets : DenseInput → List Packet := nativePackets ∘ withLocations

theorem denseIndexedDraws_polytime : ComputableInPolyTime denseIndexedDraws encDense (encList encOccurrence) :=
  indexedDraws_polytime.comp withLocations_polytime

theorem densePackets_polytime : ComputableInPolyTime densePackets encDense (encList encPacket) :=
  nativePackets_polytime.comp withLocations_polytime

attribute [local irreducible] nativePackets indexedDraws withLocations

theorem densePacketMasses_exact (p : DenseInput) :
    (densePackets p).map (fun r : Packet => r.2.2.2) =
      (denseIndexedDraws p).map (fun r : Occurrence => r.2) := by
  simpa only [densePackets, denseIndexedDraws, Function.comp_apply] using
    (packetMasses_exact (withLocations p))

end HaltingLCS.NativeCVYDensePackets

#print axioms HaltingLCS.NativeCVYDensePackets.densePackets_polytime
#print axioms HaltingLCS.NativeCVYDensePackets.densePacketMasses_exact
