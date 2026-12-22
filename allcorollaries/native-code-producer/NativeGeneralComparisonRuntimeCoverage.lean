import NativeCompleteHonestCatalogue
import NativeCVYHonestCoverage
import NativeCVYPacketSupport
import NativeKernelShortPacketFidelity
import NativeCatalogueEnumeration
import NativeGeneralComparisonPointSupport

/-! Every actually compiled Fourier mask belongs to the exact catalogue
used by the native root packet assembler. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true

namespace HaltingLCS.NativeGeneralComparison

open NativeCompleteHonestCatalogue (Ready questions tables emit)
open NativeCVYHonestCatalogue (Build fromDraws fromDraws_contains_pair fromDraws_packet_names_widths
  aliceQuestion bobQuestion visibleTag prepareBuild)
open NativeHonestDualCatalogue (Question catalogue_mem)
open NativeCVYDrawOccurrences (PointMass draws outerPoints innerPoints)
open NativeCVYDensePackets (densePackets denseIndexedDraws withLocations)
open NativeCVYPacketProducer (indexedDraws nativePackets preparedPackets)
open NativeCVYPrepared (prepare preparedDraws)
open NativeCVYHonestState (actualGeom)
open NativeCVYInventory (maskBudget countsOf)
open NativeCVYPackets (expose packetFor bobBitID)
open NativeCodeFourierTickets (Packet)
open NativeCodeFourierWords (Name Mask)
open NativeKernelPacketTable (halfCVY shortPackets questionView)
open NativeKernelShortPacketFidelity (packets_at packets_length packetAt rank)
open NativeLegalViewPackets (CoefficientView)
open Papers.LowTotalDegree.Tuple (nativeLayoutFieldBudget)

abbrev Cover (x : Ready) (q : Packet) : Prop :=
  2 ^ NativeCodeMaskDraws.totalWidth q.2.1 ≤ q.2.1.1 ∧
  q.2.2.1.1.length = q.2.1.2.2.1 ∧ q.2.2.1.2.length = q.2.1.2.2.2 ∧
  (∀ m : Mask, m.length = q.2.1.2.2.1 → m.any id = true → (false,q.1.1,m) ∈ (emit x).1) ∧
  (∀ m : Mask, m.length = q.2.1.2.2.2 → m.any id = true → (true,q.1.2,m) ∈ (emit x).1)

theorem coverFromQuestionPair (x : Ready) (q : Packet)
    (a b : Question) (ha : a ∈ questions x) (hb : b ∈ questions x)
    (hBudget : ∀ z ∈ questions x, 2^z.2.1 ≤ nativeLayoutFieldBudget z.1)
    (hAdmit : 2 ^ NativeCodeMaskDraws.totalWidth q.2.1 ≤ q.2.1.1)
    (hDims : q.2.2.1.1.length = q.2.1.2.2.1 ∧ q.2.2.1.2.length = q.2.1.2.2.2)
    (hLeft : visibleTag a = (false,q.1.1) ∧ a.2.1 = q.2.1.2.2.1)
    (hRight : visibleTag b = (true,q.1.2) ∧ b.2.1 = q.2.1.2.2.2) : Cover x q := by
  refine ⟨hAdmit,hDims.1,hDims.2,?_,?_⟩
  · intro m hm hn
    have hk := catalogue_mem (x.1.1.length,questions x) a ha (hBudget a ha) m
      (hm.trans hLeft.2.symm) hn
    change (a.2.2.1,a.2.2.2.1,m) ∈ (emit x).1 at hk
    rw [show a.2.2.1 = false from congrArg Prod.fst hLeft.1,
      show a.2.2.2.1 = q.1.1 from congrArg Prod.snd hLeft.1] at hk
    exact hk
  · intro m hm hn
    have hk := catalogue_mem (x.1.1.length,questions x) b hb (hBudget b hb) m
      (hm.trans hRight.2.symm) hn
    change (b.2.2.1,b.2.2.2.1,m) ∈ (emit x).1 at hk
    rw [show b.2.2.1 = true from congrArg Prod.fst hRight.1,
      show b.2.2.2.1 = q.1.2 from congrArg Prod.snd hRight.1] at hk
    exact hk

theorem cvyCatalogue_sub (x : Ready) {name : Name}
    (h : name ∈ (NativeCVYHonestCatalogue.emitCatalogue (x.1,x.2.1)).1) :
    name ∈ (emit x).1 := by
  change name ∈ (NativeHonestDualCatalogue.ordered (fromDraws (x.1,x.2.1))).map Prod.fst at h
  change name ∈ (NativeHonestDualCatalogue.ordered (questions x)).map Prod.fst
  obtain ⟨entry,he,rfl⟩ := List.mem_map.mp h
  apply List.mem_map.mpr
  refine ⟨entry,?_,rfl⟩
  change entry ∈ NativeHonestDualCatalogue.ordered (questions x)
  unfold NativeHonestDualCatalogue.ordered questions
  exact List.mem_flatMap.mpr (by
    obtain ⟨q,hq,hentry⟩ := List.mem_flatMap.mp he
    exact ⟨q,List.mem_append_left _ hq,hentry⟩)

private theorem denseIndexedDraws_eq (n : ℕ) (ps : List PointMass) :
    denseIndexedDraws (n,ps) = draws (countsOf (actualGeom n),ps) := by
  simp only [denseIndexedDraws, Function.comp_apply, indexedDraws, withLocations,
    preparedDraws, prepare, actualGeom]

private theorem densePackets_eq (n : ℕ) (ps : List PointMass) :
    densePackets (n,ps) = (denseIndexedDraws (n,ps)).map
      (fun r => packetFor ((actualGeom n,maskBudget n),r)) := by
  simp only [densePackets, denseIndexedDraws, Function.comp_apply, nativePackets,
    indexedDraws, preparedPackets, withLocations, prepare, actualGeom]

theorem pointedTicket_cover (x : Ready) (ps : List PointMass) (t : PointMass)
    (hd : x.2.1.2 = denseIndexedDraws (x.2.1.1,ps))
    (ht : t ∈ ps) (hp : 0 < t.2.1)
    (ho : 0 < outerPoints (countsOf (actualGeom x.2.1.1)))
    (hi : 0 < innerPoints (countsOf (actualGeom x.2.1.1))) :
    (true,bobBitID t.1,[true]) ∈ (emit x).1 := by
  let b : Build := (x.1,x.2.1)
  have hdraw : b.2.2 = draws (countsOf (actualGeom b.2.1),ps) :=
    hd.trans (denseIndexedDraws_eq _ _)
  have hKey := NativeCVYHonestCatalogue.pointedTicket_designatedKey b ps t hdraw ht hp ho hi
  exact cvyCatalogue_sub x (name := (true,bobBitID t.1,[true])) hKey

theorem shortBobKeys_cover (x : Ready) (root : NativeKernelPacketTable.Input)
    (hd : x.2.1.2 =
      denseIndexedDraws (x.2.1.1,NativeKernelPacketTable.cvyMasses (root,x.2.2)))
    (hMass : ∀ v ∈ x.2.2, 0 < v.2.2.2.2.1)
    (ho : 0 < outerPoints (countsOf (actualGeom x.2.1.1)))
    (hi : 0 < innerPoints (countsOf (actualGeom x.2.1.1)))
    (v : CoefficientView) (hv : v ∈ x.2.2) (i : Fin v.2.2.1.length) :
    (true,bobBitID (v.2.2.1.get i),[true]) ∈ (emit x).1 :=
  pointedTicket_cover x _ (shortSlotTicket v i) hd
    (shortSlotTicket_mem root x.2.2 v hv i) (hMass v hv) ho hi


theorem cvyPackets_cover (x : Ready) (ps : List PointMass)
    (hDraws : x.2.1.2 = denseIndexedDraws (x.2.1.1,ps))
    (hBudget : ∀ z ∈ questions x, 2^z.2.1 ≤ nativeLayoutFieldBudget z.1)
    (hCols : ∀ q ∈ densePackets (x.2.1.1,ps),
      q.2.2.1.1.length = q.2.1.2.2.1 ∧ q.2.2.1.2.length = q.2.1.2.2.2)
    (q : Packet) (hq : q ∈ (densePackets (x.2.1.1,ps)).map halfCVY) : Cover x q := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
  let n := x.2.1.1
  let b : Build := (x.1,x.2.1)
  rw [densePackets_eq] at hw
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
  let p : Packet := packetFor ((actualGeom n,maskBudget n),r)
  change Cover x (halfCVY p)
  have hr' : r ∈ b.2.2 := by
    change r ∈ x.2.1.2
    rw [hDraws]
    exact hr
  let e := expose (actualGeom n,r.1)
  let a := aliceQuestion ((prepareBuild b).1,e.1.1)
  let c := bobQuestion ((prepareBuild b).1,e.1.2)
  obtain ⟨ha,hc⟩ := fromDraws_contains_pair b r hr'
  have h := fromDraws_packet_names_widths b r
  have hp : p ∈ densePackets (x.2.1.1,ps) := by
    rw [densePackets_eq]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have hAdmit : 2 ^ NativeCodeMaskDraws.totalWidth (halfCVY p).2.1 ≤ (halfCVY p).2.1.1 :=
    NativeCVYPacketSupport.packetFor_admitted (n,NativeCVYDenseLocations.nativeLocations n) r
  have ha' : a ∈ questions x := List.mem_append_left _ ha
  have hc' : c ∈ questions x := List.mem_append_left _ hc
  exact coverFromQuestionPair x (halfCVY p) a c ha' hc' hBudget hAdmit
    (hCols p hp) ⟨h.1,h.2.1⟩ ⟨h.2.2.1,h.2.2.2⟩

theorem shortPackets_cover (x : Ready)
    (hBudget : ∀ z ∈ questions x, 2^z.2.1 ≤ nativeLayoutFieldBudget z.1)
    (hAdmit : ∀ q ∈ shortPackets bobBitID x.2.2,
      2^NativeCodeMaskDraws.totalWidth q.2.1 ≤ q.2.1.1)
    (hBob : ∀ v ∈ x.2.2, ∀ i : Fin v.2.2.1.length,
      (true,bobBitID (v.2.2.1.get i),[true]) ∈ (emit x).1)
    (q : Packet) (hq : q ∈ shortPackets bobBitID x.2.2) : Cover x q := by
  obtain ⟨v,hv,hq₀⟩ := List.mem_flatMap.mp hq
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hq₀
  let i : Fin v.2.2.1.length := j.cast (packets_length bobBitID v)
  have hq' : packetAt bobBitID v i = q := (packets_at bobBitID v i).symm.trans hj
  have hA := hAdmit q hq
  rw [← hq'] at hA ⊢
  let a := NativeShortHonestCatalogue.question (v,tables x.1)
  have ha : a ∈ questions x :=
    List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
  have hdL : (packetAt bobBitID v i).2.2.1.1.length = rank v := by
    simp only [packetAt,NativeCodePulledMasks.columns,List.length_ofFn]
  refine ⟨hA,hdL,rfl,?_,?_⟩
  · intro m hm hn
    exact catalogue_mem (x.1.1.length,questions x) a ha (hBudget a ha) m hm hn
  · intro m hm hn
    have hb : m = [true] := by
      change m.length = 1 at hm
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hm
      cases b
      · simp at hn
      · rfl
    rw [hb]
    exact hBob v hv i

end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.pointedTicket_cover
#print axioms HaltingLCS.NativeGeneralComparison.shortBobKeys_cover
#print axioms HaltingLCS.NativeGeneralComparison.cvyPackets_cover
#print axioms HaltingLCS.NativeGeneralComparison.shortPackets_cover
