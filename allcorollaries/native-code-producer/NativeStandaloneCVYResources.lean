import NativeStandaloneCVY

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace HaltingLCS.NativeStandaloneCVY

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY
open NativeRootMassArithmetic (Fraction encFrac)
open NativeCVYDrawOccurrences NativeCVYLines NativeCVYDenseLocations
open NativeCVYDensePackets NativeCVYInventory NativeCVYExposureGeometry
open NativeCVYPacketProducer NativeCVYPrepared
open NativeKernelDraws (weightedNames)
open NativeCodeFourierTickets (encPacket Packet)
open NativeCVYPackets NativeCVYComparisonMaps NativeCVYPointLookup
open NativeCVYFullPacketLaw NativeCVYGeometryExact NativeCVYConcreteCodes
open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] densePackets geometry maskBudget expose weightedNames
attribute [local irreducible] compile

theorem logs_dimensions (n : ℕ) :
    (manuscriptDim (n,true)+1) * manuscriptFieldBits n ≤ 792 * bitGridSide n := by
  obtain ⟨_,hi⟩ := cvyBit_log_products n
  change (bitInnerDim n+1) * manuscriptFieldBits n ≤ 792 * bitGridSide n
  calc
    _ ≤ (bitInnerDim n+1) * (3 * bitFieldExponent 3200 n) :=
      Nat.mul_le_mul_left _ (manuscriptFieldBits_le n)
    _ = 3 * ((bitInnerDim n+1) * bitFieldExponent 3200 n) := by ring
    _ ≤ 3 * (264 * bitGridSide n) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

#eval IO.eprintln "CVY resources: widths"
theorem emitted_dimensions (w : List Fraction) (p : Packet) (hp : p ∈ (compile w).2) :
    p.2.1.2.2.1 = (manuscriptDim (w.length,true)+1)*manuscriptFieldBits w.length ∧
      p.2.1.2.1 ≤ 792*bitGridSide w.length ∧ p.2.1.2.2.2 ≤ 792*bitGridSide w.length := by
  let n := w.length
  have hf : (fieldParams (geometry (n,nativeLocations n))).1 = manuscriptFieldBits n := by
    unfold fieldParams geometry
    rfl
  have hs : innerDim (geometry (n,nativeLocations n)) = manuscriptDim (n,true) :=
    innerDim_exact _
  have hp' : p ∈ densePackets (n,weightedNames w) := by
    simpa only [compile] using hp
  have hh : (packetCore p,p.2.2.2) ∈ (densePackets (n,weightedNames w)).map
      (fun q => (packetCore q,q.2.2.2)) := List.mem_map.mpr ⟨p,hp',rfl⟩
  rw [densePacketPayloads_exact] at hh
  obtain ⟨r,_,hr⟩ := List.mem_map.mp hh
  have he := congrArg (fun z : PacketCore × Fraction => z.1.2.1) hr
  dsimp only [compileTestCore,packetCore] at he
  simp only [makePacket] at he
  rw [hf,hs] at he
  have hA : p.2.1.2.2.1 = (manuscriptDim (n,true)+1)*manuscriptFieldBits n :=
    (congrArg (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1) he).symm
  have hW : p.2.1.2.1 = if (expose (geometry (n,nativeLocations n),r.1)).2.2 then 1
      else manuscriptFieldBits n := (congrArg (fun q : ℕ × ℕ × ℕ × ℕ => q.2.1) he).symm
  have hB : p.2.1.2.2.2 = p.2.1.2.1 := by
    rw [hW]
    exact (congrArg (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2) he).symm
  have hb := logs_dimensions n
  have h1 : 1 ≤ 792 * bitGridSide w.length :=
    Nat.mul_pos (by decide) ((by decide : 0 < 4).trans_le (bitGridSide_ge_four w.length))
  refine ⟨hA,?_,?_⟩
  · rw [hW]
    split
    · exact h1
    · exact (Nat.le_mul_of_pos_left _ (by omega)).trans hb
  · rw [hB,hW]
    split
    · exact h1
    · exact (Nat.le_mul_of_pos_left _ (by omega)).trans hb


theorem side_logarithmic (n : ℕ) (hn : 0 < n) : bitGridSide n ≤ 4 * Nat.clog 2 (n+1) := by
  have h : 0 < Nat.clog 2 (n+1) := Nat.clog_pos (by decide) (by omega)
  unfold bitGridSide bitPaddedCount
  rcases le_total 16 n with hl | hl
  · rw [max_eq_right hl]
    have hm : Nat.clog 2 n ≤ Nat.clog 2 (n+1) := Nat.clog_mono_right 2 (Nat.le_succ n)
    omega
  · rw [max_eq_left hl]
    change 4 ≤ _
    omega


theorem dimensions_logarithmic (w : List Fraction) (h : 0 < w.length)
    (p : Packet) (hp : p ∈ (compile w).2) :
    p.2.1.2.2.1 ≤ 3168 * Nat.clog 2 (w.length+1) ∧
    p.2.1.2.1 ≤ 3168 * Nat.clog 2 (w.length+1) ∧
    p.2.1.2.2.2 ≤ 3168 * Nat.clog 2 (w.length+1) := by
  obtain ⟨hA,hW,hB⟩ := emitted_dimensions w p hp
  have hw := Nat.mul_le_mul_left 792 (side_logarithmic w.length h)
  rw [← Nat.mul_assoc] at hw
  exact ⟨(hA.le.trans (logs_dimensions w.length)).trans hw,hW.trans hw,hB.trans hw⟩

/-- A question list may keep repeated names; listing all used names still
takes at most one entry per test per role, plus the designated Bob names. -/
def aliceCatalogue (w : List Fraction) : List ℕ := (compile w).2.map (fun p => p.1.1)
def bobCatalogue (w : List Fraction) : List ℕ :=
  (compile w).1 ++ (compile w).2.map (fun p => p.1.2)

theorem catalogue_lengths (w : List Fraction) :
    (aliceCatalogue w).length = (compile w).2.length ∧
      (bobCatalogue w).length = w.length + (compile w).2.length := by
  simp only [aliceCatalogue,bobCatalogue,List.length_map,List.length_append]
  simp only [compile,List.length_map,List.length_range,and_self]

end HaltingLCS.NativeStandaloneCVY

#print axioms HaltingLCS.NativeStandaloneCVY.logs_dimensions
#print axioms HaltingLCS.NativeStandaloneCVY.catalogue_lengths
#print axioms HaltingLCS.NativeStandaloneCVY.dimensions_logarithmic
