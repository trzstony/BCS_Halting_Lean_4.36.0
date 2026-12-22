import NativeCVYDensePackets
import NativeCVYOccurrenceSupport

/-! The actual dense packet table always fits the executable Fourier
mask budget. Under the enclosing point law's input convention its exact
occurrence weights have positive numerators and denominators. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

namespace HaltingLCS.NativeCVYPacketSupport

open HaltingLCS.NativeCVYDensePackets HaltingLCS.NativeCVYPacketProducer HaltingLCS.NativeCVYPrepared
open HaltingLCS.NativeCVYInventory HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDrawOccurrences HaltingLCS.NativeCVYOccurrenceSupport
open HaltingLCS.NativeCVYPackets HaltingLCS.NativeCVYLines
open HaltingLCS.NativeCVYDenseLocations (nativeLocations)
open HaltingLCS.NativeCodeFourierTickets (Packet)
open HaltingLCS.NativeCodeMaskDraws (totalWidth)
open Papers.LowTotalDegree.BCSHalting.CVY (bitGridSide bitGridSide_ge_four)

private theorem fieldBits_positive (n : ℕ) : 0 < manuscriptFieldBits n := by
  have hh := bitGridSide_ge_four n
  have h : 1 < manuscriptTarget n :=
    (show 1 < bitGridSide n by omega).trans_le (le_max_left ..)
  exact Nat.clog_pos (by decide) h

theorem packetFor_admitted (p : LocationInput) (r : Occurrence) :
    2^totalWidth (packetFor ((geometry p,maskBudget p.1),r)).2.1 ≤ maskBudget p.1 := by
  let n := p.1
  let e := manuscriptFieldBits n
  let s := manuscriptDim (n,true)
  let bit := (expose (geometry p,r.1)).2.2
  let t := if bit then 1 else e
  have ht : t ≤ e := by
    simp only [t]
    split
    · exact fieldBits_positive n
    · exact le_rfl
  change 2^(t+((s+1)*e)+t) ≤ maskBudget n
  have hw : t+((s+1)*e)+t ≤ e*(s+3) := by
    calc
      _ ≤ e+((s+1)*e)+e := Nat.add_le_add (Nat.add_le_add_right ht _) ht
      _ = _ := by ring
  exact (Nat.pow_le_pow_right (by decide) hw).trans (scalarWidth_admitted n)

theorem densePackets_support (p : DenseInput) (hp : ∀ w ∈ p.2, 0 < w.2.2)
    (q : Packet) (hq : q ∈ densePackets p) :
    2^totalWidth q.2.1 ≤ q.2.1.1 ∧ PositiveMass q.2.2.2 := by
  simp only [densePackets, Function.comp_apply, nativePackets, preparedPackets,
    withLocations, prepare, preparedDraws] at hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact ⟨packetFor_admitted (p.1,nativeLocations p.1) r, draws_positive _ hp r hr⟩

end HaltingLCS.NativeCVYPacketSupport

#print axioms HaltingLCS.NativeCVYPacketSupport.densePackets_support
