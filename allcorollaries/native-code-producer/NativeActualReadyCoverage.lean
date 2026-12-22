import NativeActualReadyDomain
import NativeActualRootHonestLinear
import NativeActualShortDenominators
import NativeGeneralComparisonRuntimeCoverage

/-! Exact mask coverage for the packets and catalogue emitted from the
same root input. A positive weighted input ticket supplies every
designated Bob key, and positive short slot occurrences supply every
short-branch Bob key. Native CVY packet dimensions are just the lengths
of its two actual column lists. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 260000
set_option maxRecDepth 1800

namespace HaltingLCS.NativeActualReadyCoverage

open HaltingLCS.NativeRootKernelChecks (Input compileInput labels checks)
open HaltingLCS.NativeCompleteHonestCatalogue (data emit)
open HaltingLCS.NativeActualPacketSplice (root size short points data_size data_short data_draws packets_eq)
open HaltingLCS.NativeCVYDrawOccurrences (PointMass outerPoints innerPoints)
open HaltingLCS.NativeCVYDensePackets (densePackets denseIndexedDraws withLocations)
open HaltingLCS.NativeCVYInventory (profile countsOf maskBudget)
open HaltingLCS.NativeCVYHonestState (actualGeom)
open HaltingLCS.NativeCVYPackets (packetFor bobBitID)
open HaltingLCS.NativeCVYLines (ambient manuscriptBudget manuscriptFieldBits manuscriptDim
  manuscriptBudget_admits)
open HaltingLCS.NativeKernelPacketTable (cvyMasses halfCVY shortPackets)
open HaltingLCS.NativeConcreteKernelSetup (Selected)
open HaltingLCS.NativeActualNestedShape (ws outerArity)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeViewSlotLaw (halfInput)
open HaltingLCS.NativeCodeFourierTickets (Packet)
open HaltingLCS.NativeLegalViewPackets (CoefficientView)
open HaltingLCS.NativeCVYOccurrenceSupport (PositiveMass)
open HaltingLCS.NativeGeneralComparison (Cover pointedTicket_cover shortBobKeys_cover
  cvyPackets_cover shortPackets_cover inputTicket_mem cvyMasses_den_pos)
open Papers.LowTotalDegree.Tuple (nativeBoundedEnumeration_exact native_enumList_eq_counted)

noncomputable section

attribute [local irreducible] data densePackets denseIndexedDraws packetFor
  NativeKernelViews.table NativeKernelNestedViews.shortTable NativeKernelCanonicalTable.nth
  NativeKernelFourierBudget.budget NativeKernelNestedViews.auxWidth
  NativeFieldMasks.fieldWidth NativeFieldMasks.kernelTarget
  manuscriptFieldBits manuscriptDim manuscriptBudget

theorem ambient_count (k : ℕ) (b : Bool) :
    (ambient (profile (k,b))).length = 2^(manuscriptFieldBits k * manuscriptDim (k,b)) := by
  simp only [ambient,profile,List.length_map]
  rw [nativeBoundedEnumeration_exact (manuscriptBudget_admits (k,b)),
    ← native_enumList_eq_counted, Cslib.BitString.length_enumList]

theorem outer_count_pos (k : ℕ) : 0 < outerPoints (countsOf (actualGeom k)) := by
  change 0 < (ambient (profile (k,false))).length
  rw [ambient_count]
  exact Nat.two_pow_pos _

theorem inner_count_pos (k : ℕ) : 0 < innerPoints (countsOf (actualGeom k)) := by
  change 0 < (ambient (profile (k,true))).length
  rw [ambient_count]
  exact Nat.two_pow_pos _

section Columns

open HaltingLCS.NativeKernelLinePower (PowerInput nativeEvalColumns nativePowers)
open HaltingLCS.NativeCVYComparisonMaps (CVYCompared makePacket zeroPower)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeColumns (fieldMatrix fieldRows)
open Cslib.BitString (listSingles)

private theorem flatMap_length {A B : Type} (xs : List A) (f : A → List B) (k : ℕ)
    (h : ∀ a ∈ xs, (f a).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,
      h a List.mem_cons_self,ih (fun b hb => h b (List.mem_cons_of_mem a hb)),Nat.add_comm]

private theorem evalColumns_length (p : PowerInput) :
    (nativeEvalColumns p).length = (p.2+1)*p.1.1.1 := by
  unfold nativeEvalColumns fieldMatrix
  rw [flatMap_length _ _ p.1.1.1
    (fun a _ => by simp only [fieldRows,List.length_map,List.length_range])]
  simp only [nativePowers,List.length_map,List.length_range]

theorem makePacket_columns (p : CVYCompared) :
    (makePacket p).2.2.1.1.length = (makePacket p).2.1.2.2.1 ∧
      (makePacket p).2.2.1.2.length = (makePacket p).2.1.2.2.2 := by
  rcases p with ⟨q,b,p,bit,w⟩
  cases bit
  · change (nativeEvalColumns p).length = (p.2+1)*p.1.1.1 ∧
      (listSingles p.1.1.1).length = p.1.1.1
    exact ⟨evalColumns_length p,by simp only [listSingles,List.length_map,List.length_range]⟩
  · change ((nativeEvalColumns (zeroPower p)).map fun r => [r.headD false]).length =
      (p.2+1)*p.1.1.1 ∧ ([[true]] : List (List Bool)).length = 1
    rw [List.length_map]
    exact ⟨evalColumns_length (zeroPower p),rfl⟩

theorem packetFor_columns (p : NativeCVYPackets.PacketInput) :
    (packetFor p).2.2.1.1.length = (packetFor p).2.1.2.2.1 ∧
      (packetFor p).2.2.1.2.length = (packetFor p).2.1.2.2.2 := by
  unfold packetFor
  exact makePacket_columns _

open HaltingLCS.NativeCVYPacketProducer (nativePackets indexedDraws preparedPackets)
open HaltingLCS.NativeCVYPrepared (prepare preparedDraws)

theorem dense_columns (k : ℕ) (ps : List PointMass) (p : Packet)
    (hp : p ∈ densePackets (k,ps)) :
    p.2.2.1.1.length = p.2.1.2.2.1 ∧ p.2.2.1.2.length = p.2.1.2.2.2 := by
  simp only [densePackets,Function.comp_apply,nativePackets,preparedPackets,withLocations,
    prepare,preparedDraws] at hp
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact packetFor_columns _

end Columns

variable (x : Input)
variable (S : Selected (labels x).length) (μs : Fin (labels x).length → Fraction)
local notation "n" => (labels x).length
local notation "B" => NativeKernelFourierBudget.budget n
local notation "A" => checks x
local notation "I" => Fin (ws S A B μs).length
local notation "L" => outerArity S A B μs

theorem ready_draws :
    (data x).2.1.2 = denseIndexedDraws ((data x).2.1.1,points x) := by
  rw [data_size,data_draws]

theorem designated_ticket_mem (hm : List.ofFn μs = (compileInput x).2) (j : Fin n) :
    halfInput (j.val,μs j) ∈ points x := by
  change halfInput (j.val,μs j) ∈ cvyMasses (root x,short x)
  apply inputTicket_mem
  change (j.val,μs j) ∈ NativeKernelDraws.weightedNames (compileInput x).2
  rw [← hm, NativeKernelDrawFaithful.weightedNames_exact]
  exact List.mem_ofFn.mpr ⟨j,rfl⟩

theorem designated_bob (hm : List.ofFn μs = (compileInput x).2)
    (hnum : ∀ j, 0 < (μs j).1) (j : Fin n) :
    (true,bobBitID j.val,[true]) ∈ (emit (data x)).1 :=
  pointedTicket_cover (data x) (points x) (halfInput (j.val,μs j)) (ready_draws x)
    (designated_ticket_mem x μs hm j) (hnum j) (outer_count_pos _) (inner_count_pos _)

theorem qInput_bob (hm : List.ofFn μs = (compileInput x).2)
    (hnum : ∀ j, 0 < (μs j).1) (j : Fin n) :
    (true,bobBitID (NativeActualRootHonestLinear.qInput x S μs j).val,[true]) ∈ (emit (data x)).1 := by
  rw [NativeActualRootHonestLinear.qInput_val]
  exact designated_bob x μs hm hnum j

theorem ready_short_positive (inner : ∀ i : I, Selected (L i))
    (hm : List.ofFn μs = (compileInput x).2) (hnum : ∀ j, 0 < (μs j).1)
    (v : CoefficientView) (hv : v ∈ (data x).2.2) : 0 < v.2.2.2.2.1 := by
  rw [NativeActualReadyDomain.short_saved x μs hm] at hv
  exact NativeActualShortPositive.short_all_positive S A B μs inner hnum v hv

theorem ready_short_den_positive (inner : ∀ i : I, Selected (L i))
    (hm : List.ofFn μs = (compileInput x).2) (hden : ∀ j, 0 < (μs j).2)
    (v : CoefficientView) (hv : v ∈ (data x).2.2) : 0 < v.2.2.2.2.2 := by
  rw [NativeActualReadyDomain.short_saved x μs hm] at hv
  exact NativeActualShortDenominators.short_den_positive S A B μs inner hden v hv

theorem point_den_positive (inner : ∀ i : I, Selected (L i))
    (hm : List.ofFn μs = (compileInput x).2) (hden : ∀ j, 0 < (μs j).2)
    (t : PointMass) (ht : t ∈ points x) : 0 < t.2.2 := by
  have hi : ∀ w ∈ (root x).2, 0 < w.2 := by
    intro w hw
    change w ∈ (compileInput x).2 at hw
    rw [← hm] at hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact hden j
  have hs : ∀ v ∈ short x, 0 < v.2.2.2.2.2 := by
    intro v hv
    apply ready_short_den_positive x S μs inner hm hden v
    rwa [data_short]
  exact cvyMasses_den_pos (root x) (short x) hi hs t ht

theorem short_bob (inner : ∀ i : I, Selected (L i))
    (hm : List.ofFn μs = (compileInput x).2) (hnum : ∀ j, 0 < (μs j).1)
    (v : CoefficientView) (hv : v ∈ (data x).2.2) (i : Fin v.2.2.1.length) :
    (true,bobBitID (v.2.2.1.get i),[true]) ∈ (emit (data x)).1 := by
  have hd : (data x).2.1.2 = denseIndexedDraws
      ((data x).2.1.1,cvyMasses (root x,(data x).2.2)) := by
    rw [data_short]
    exact ready_draws x
  exact shortBobKeys_cover (data x) (root x) hd (ready_short_positive x S μs inner hm hnum)
    (outer_count_pos _) (inner_count_pos _) v hv i

theorem ready_short_admitted (hm : List.ofFn μs = (compileInput x).2) (hn : 0 < n)
    (q : Packet) (hq : q ∈ shortPackets bobBitID (data x).2.2) :
    2^NativeCodeMaskDraws.totalWidth q.2.1 ≤ q.2.1.1 := by
  rw [NativeActualReadyDomain.short_saved x μs hm] at hq
  exact (NativeCodeMaskDraws.admitted_iff _).mp
    (NativeKernelShortPacketFidelity.actual_packets_admitted bobBitID n hn A (List.ofFn μs) hq)

theorem ready_cover (inner : ∀ i : I, Selected (L i))
    (hm : List.ofFn μs = (compileInput x).2) (hn : 0 < n) (hnum : ∀ j, 0 < (μs j).1)
    (q : Packet) (hq : q ∈ NativeKernelCompletePacketRuntime.packets (root x)) : Cover (data x) q := by
  rw [packets_eq x] at hq
  have hbudget := NativeActualReadyDomain.ready_question_budgets x μs hm hn
  rcases List.mem_append.mp hq with h | h
  · apply cvyPackets_cover (data x) (points x) (ready_draws x) hbudget
      (dense_columns (data x).2.1.1 (points x)) q
    rw [data_size]
    exact h
  · apply shortPackets_cover (data x) hbudget
      (ready_short_admitted x μs hm hn) (short_bob x S μs inner hm hnum) q
    rw [data_short]
    exact h

theorem ready_packet_positive (inner : ∀ i : I, Selected (L i))
    (hm : List.ofFn μs = (compileInput x).2)
    (hnum : ∀ j, 0 < (μs j).1) (hden : ∀ j, 0 < (μs j).2)
    (q : Packet) (hq : q ∈ NativeKernelCompletePacketRuntime.packets (root x)) :
    PositiveMass q.2.2.2 := by
  rw [packets_eq x] at hq
  rcases List.mem_append.mp hq with h | h
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    have H := (NativeCVYPacketSupport.densePackets_support (size x,points x)
      (point_den_positive x S μs inner hm hden) p hp).2
    exact ⟨H.1,Nat.mul_pos (by decide) H.2⟩
  · obtain ⟨v,hv,hq₀⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hq₀
    let i : Fin v.2.2.1.length := j.cast (NativeKernelShortPacketFidelity.packets_length bobBitID v)
    have hq' : NativeKernelShortPacketFidelity.packetAt bobBitID v i = q :=
      (NativeKernelShortPacketFidelity.packets_at bobBitID v i).symm.trans hj
    have hv' : v ∈ (data x).2.2 := by rwa [data_short]
    rw [← hq']
    exact ⟨ready_short_positive x S μs inner hm hnum v hv',
      Nat.mul_pos (ready_short_den_positive x S μs inner hm hden v hv')
        (Nat.mul_pos (by decide) (Nat.zero_lt_of_lt i.isLt))⟩

end
end HaltingLCS.NativeActualReadyCoverage

#print axioms HaltingLCS.NativeActualReadyCoverage.ambient_count
#print axioms HaltingLCS.NativeActualReadyCoverage.outer_count_pos
#print axioms HaltingLCS.NativeActualReadyCoverage.inner_count_pos
#print axioms HaltingLCS.NativeActualReadyCoverage.makePacket_columns
#print axioms HaltingLCS.NativeActualReadyCoverage.packetFor_columns
#print axioms HaltingLCS.NativeActualReadyCoverage.dense_columns
#print axioms HaltingLCS.NativeActualReadyCoverage.ready_draws
#print axioms HaltingLCS.NativeActualReadyCoverage.designated_ticket_mem
#print axioms HaltingLCS.NativeActualReadyCoverage.designated_bob
#print axioms HaltingLCS.NativeActualReadyCoverage.qInput_bob
#print axioms HaltingLCS.NativeActualReadyCoverage.ready_short_positive
#print axioms HaltingLCS.NativeActualReadyCoverage.ready_short_den_positive
#print axioms HaltingLCS.NativeActualReadyCoverage.point_den_positive
#print axioms HaltingLCS.NativeActualReadyCoverage.short_bob
#print axioms HaltingLCS.NativeActualReadyCoverage.ready_short_admitted
#print axioms HaltingLCS.NativeActualReadyCoverage.ready_cover
#print axioms HaltingLCS.NativeActualReadyCoverage.ready_packet_positive
