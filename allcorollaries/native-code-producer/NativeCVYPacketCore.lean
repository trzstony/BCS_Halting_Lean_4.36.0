import NativeCVYDensePackets
import NativeCVYOccurrenceLaw

/-! Deterministic packet payload compilation preserves the ordered occurrence masses. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 350000

namespace HaltingLCS.NativeCVYFullPacketLaw

open HaltingLCS.NativeCVYInventory HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDenseLocations HaltingLCS.NativeCVYPackets
open HaltingLCS.NativeCVYDrawOccurrences HaltingLCS.NativeCVYOccurrenceLaw
open HaltingLCS.NativeCVYDensePackets HaltingLCS.NativeCVYPacketProducer HaltingLCS.NativeCVYPrepared
open HaltingLCS.NativeCodeFourierTickets (Packet Matrices)
open HaltingLCS.NativeCVYComparisonMaps (makePacket scalarMaps bitMaps)

noncomputable section

variable {n : ℕ}
local notation "g₀" => geometry (n,nativeLocations n)

attribute [local irreducible] geometry countsOf expose nativeLocations maskBudget aliceID bobID
  fieldParams innerDim scalarMaps bitMaps

abbrev PacketCore := (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × Matrices

def packetCore (p : Packet) : PacketCore := (p.1,p.2.1,p.2.2.1)

def compileTestCore (e : RawTest) : PacketCore :=
  packetCore (makePacket ((aliceID e.1.1,bobID e.1.2),maskBudget n,
    ((fieldParams g₀,e.2.1),innerDim g₀),e.2.2,1,1))

#eval IO.eprintln "CVY packet payload: per occurrence"
theorem core_eq (r : Occurrence) :
    packetCore (packetFor ((g₀,maskBudget n),r)) =
      compileTestCore (n := n) (expose (g₀,r.1)) := by
  simp only [packetCore,packetFor,compileTestCore,makePacket]

private theorem densePackets_map (p : List PointMass) :
    densePackets (n,p) = (draws (countsOf g₀,p)).map
      (fun r : Occurrence => packetFor ((g₀,maskBudget n),r)) := by
  simp only [densePackets, Function.comp_apply, withLocations, nativePackets,
    preparedPackets, prepare, preparedDraws]

attribute [local irreducible] makePacket densePackets packetFor

#eval IO.eprintln "CVY packet payload: ordered list"
/-- The compiler maps the draw occurrence list in order, retaining each
original individual weight, even for draws with the same test payload. -/
theorem densePacketPayloads_exact (p : List PointMass) :
    (densePackets (n,p)).map (fun q => (packetCore q,q.2.2.2)) =
      (draws (countsOf g₀,p)).map
        (fun r : Occurrence => (compileTestCore (n := n) (expose (g₀,r.1)),r.2)) := by
  rw [densePackets_map, List.map_map]
  apply List.map_congr_left
  intro r _
  exact Prod.ext (core_eq (n := n) r) (packetFor_exact_mass ((g₀,maskBudget n),r))

theorem expectation_compile (p : List PointMass) (f : PacketCore → ℝ) :
    expectation ((densePackets (n,p)).map (fun q => (packetCore q,q.2.2.2))) f =
      expectation (draws (countsOf g₀,p)) (fun d => f (compileTestCore (n := n) (expose (g₀,d)))) := by
  rw [densePacketPayloads_exact]
  simp only [expectation,List.map_map,Function.comp_def]


end

end HaltingLCS.NativeCVYFullPacketLaw

#print axioms HaltingLCS.NativeCVYFullPacketLaw.densePacketPayloads_exact
#print axioms HaltingLCS.NativeCVYFullPacketLaw.expectation_compile
