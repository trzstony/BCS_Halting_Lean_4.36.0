import NativeCodeMaskDraws
import NativeCodeFourierWords
import NativeCodePulledMasks
import NativeRootMassArithmetic

set_option maxHeartbeats 550000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency true

/-! Conditional native Section 3 Fourier occurrence compiler from a
serialized test table. Each test packet supplies its actual test weight,
the two question labels, three mask widths and budget, and both linear
comparison maps as binary column matrices. -/

namespace HaltingLCS.NativeCodeFourierTickets

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeRootMassArithmetic (Fraction encFrac value)
open HaltingLCS.NativeCodeFourierWords
open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeRelations
open CVYBase (Bits pulledMask)
open HaltingLCS.NativeDetectorFidelity (maskWire)

abbrev Questions := ℕ × ℕ
abbrev ColumnArray := List (List Bool)
abbrev Matrices := ColumnArray × ColumnArray
abbrev Packet := Questions × NativeCodeMaskDraws.Input × Matrices × Fraction
abbrev Ticket := Word × Fraction
abbrev PacketDraw := Packet × NativeCodeMaskDraws.Ticket

def encQuestions : Questions ↪ List Bool := encPair encNat encNat
def encColumnArray : ColumnArray ↪ List Bool := encList encBits
def encMatrices : Matrices ↪ List Bool := encPair encColumnArray encColumnArray
def encPacket : Packet ↪ List Bool :=
  encPair encQuestions (encPair NativeCodeMaskDraws.encInput (encPair encMatrices encFrac))
def encTicket : Ticket ↪ List Bool := encPair encWord encFrac
def encPacketDraw : PacketDraw ↪ List Bool :=
  encPair encPacket NativeCodeMaskDraws.encTicket

def pulledControls (p : PacketDraw) : Controls :=
  let ⟨w,t,u⟩ := p.2.1
  let ⟨L,R⟩ := p.1.2.2.1
  (p.1.1, (NativeCodePulledMasks.pull (L,w),t), (NativeCodePulledMasks.pull (R,w),u))

theorem pulledControls_polytime :
    ComputableInPolyTime pulledControls encPacketDraw encControls := by
  let e := NativeCodeMaskDraws.encTicket
  have hp : ComputableInPolyTime (fun p : PacketDraw => p.1) encPacketDraw encPacket :=
    fst encPacket e
  have hd : ComputableInPolyTime (fun p : PacketDraw => p.2.1) encPacketDraw NativeCodeMaskDraws.encDraw :=
    (snd encPacket e).fst'
  have hM : ComputableInPolyTime (fun p : PacketDraw => p.1.2.2.1) encPacketDraw encMatrices :=
    hp.snd'.snd'.fst'
  have hL : ComputableInPolyTime (fun p : PacketDraw =>
      NativeCodePulledMasks.pull (p.1.2.2.1.1,p.2.1.1)) encPacketDraw encBits :=
    NativeCodePulledMasks.pull_polytime.comp (hM.fst'.prod hd.fst')
  have hR : ComputableInPolyTime (fun p : PacketDraw =>
      NativeCodePulledMasks.pull (p.1.2.2.1.2,p.2.1.1)) encPacketDraw encBits :=
    NativeCodePulledMasks.pull_polytime.comp (hM.snd'.prod hd.fst')
  exact hp.fst'.prod ((hL.prod hd.snd'.fst').prod (hR.prod hd.snd'.snd'))

def packDraw (p : PacketDraw) : Ticket :=
  (fourierWord (pulledControls p), (p.1.2.2.2.1 * p.2.2.1,p.1.2.2.2.2 * p.2.2.2))

theorem packDraw_polytime : ComputableInPolyTime packDraw encPacketDraw encTicket := by
  have hp := fst encPacket NativeCodeMaskDraws.encTicket
  have hd := snd encPacket NativeCodeMaskDraws.encTicket
  have a : ComputableInPolyTime (fun p : PacketDraw => p.1.2.2.2) encPacketDraw encFrac :=
    hp.snd'.snd'.snd'
  have b : ComputableInPolyTime (fun p : PacketDraw => p.2.2) encPacketDraw encFrac := hd.snd'
  have hn := binary_mul' a.fst' b.fst'
  have hd := binary_mul' a.snd' b.snd'
  exact (fourierWord_polytime.comp pulledControls_polytime).prod (hn.prod hd)

theorem packDraw_weight (p : PacketDraw) :
    value (packDraw p).2 = value p.1.2.2.2 * value p.2.2 := by
  simp only [packDraw, value, Nat.cast_mul, mul_div_mul_comm]

def forPacket (p : Packet) : List Ticket :=
  (NativeCodeMaskDraws.draws p.2.1).map (fun a => packDraw (p,a))

theorem forPacket_polytime : ComputableInPolyTime forPacket encPacket (encList encTicket) := by
  let e := encPair NativeCodeMaskDraws.encInput (encPair encMatrices encFrac)
  have h : ComputableInPolyTime (fun p : Packet => p.2.1) encPacket NativeCodeMaskDraws.encInput :=
    (snd encQuestions e).fst'
  exact mapWithInput (NativeCodeMaskDraws.draws_polytime.comp h) packDraw_polytime

def forTable (t : List Packet) : List Ticket := t.flatMap forPacket

theorem forTable_polytime :
    ComputableInPolyTime forTable (encList encPacket) (encList encTicket) := by
  let e := encList encPacket
  exact flatMapWithInput id' (forPacket_polytime.comp (snd e encPacket))

theorem forPacket_exact (p : Packet)
    (h : 2 ^ NativeCodeMaskDraws.totalWidth p.2.1 ≤ p.2.1.1) :
    forPacket p = (NativeCodeMaskDraws.grid p.2.1).map (fun a =>
      (fourierWord (pulledControls (p,a,1,2 ^ NativeCodeMaskDraws.totalWidth p.2.1)),
      (p.2.2.2.1,p.2.2.2.2 * 2 ^ NativeCodeMaskDraws.totalWidth p.2.1))) := by
  unfold forPacket
  rw [NativeCodeMaskDraws.draws_exact h, NativeCodeMaskDraws.grid_exact h]
  simp only [List.map_map, Function.comp_def, packDraw, Nat.mul_one]

theorem packetWord_exact {i j k : ℕ} (a b : ℕ) (budget n d : ℕ)
    (L : Bits (Fin i) →ₗ[ZMod 2] Bits (Fin k)) (R : Bits (Fin j) →ₗ[ZMod 2] Bits (Fin k))
    (w : Bits (Fin k)) (t : Bits (Fin i)) (u : Bits (Fin j)) (den : ℕ) :
    (packDraw (((a,b),(budget,k,i,j),(NativeCodePulledMasks.columns L,
      NativeCodePulledMasks.columns R),(n,d)), ((rowOf w,rowOf t,rowOf u),1,den))).1 =
      namedComparisonWord (tag false a) (tag true b) (pulledMask L w) t (pulledMask R w) u := by
  change fourierWord ((a,b),(NativeCodePulledMasks.pull (NativeCodePulledMasks.columns L,maskWire w),
    rowOf t),(NativeCodePulledMasks.pull (NativeCodePulledMasks.columns R,maskWire w),rowOf u)) = _
  rw [NativeCodePulledMasks.pull_exact, NativeCodePulledMasks.pull_exact]
  exact fourierWord_exact a b (pulledMask L w) t (pulledMask R w) u

theorem forPacket_mass (p : Packet)
    (h : 2 ^ NativeCodeMaskDraws.totalWidth p.2.1 ≤ p.2.1.1)
    (hd : 0 < p.2.2.2.2) : ((forPacket p).map (value ∘ Prod.snd)).sum = value p.2.2.2 := by
  have hn : (p.2.2.2.2 : ℚ) ≠ 0 := by positivity
  have hp : ((2 : ℕ)^NativeCodeMaskDraws.totalWidth p.2.1 : ℚ) ≠ 0 := by positivity
  have hl := (NativeCodeMaskDraws.grid_length h).trans (NativeCodeMaskDraws.denominator_eq p.2.1).symm
  simp only [forPacket_exact p h, List.map_map, Function.comp_def, value,
    List.map_const', List.sum_replicate, nsmul_eq_mul, hl, Nat.cast_mul]
  field_simp <;> ring

theorem forTable_mass (packets : List Packet)
    (h : ∀ p ∈ packets, (2 ^ NativeCodeMaskDraws.totalWidth p.2.1 ≤ p.2.1.1) ∧ 0 < p.2.2.2.2) :
    ((forTable packets).map (value ∘ Prod.snd)).sum =
      (packets.map (fun p => value p.2.2.2)).sum := by
  induction packets with
  | nil => rfl
  | cons p packets ih =>
    obtain ⟨hb,hd⟩ := h p (List.mem_cons_self ..)
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [forTable, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, forPacket_mass p hb hd] at ht ⊢
    rw [ht]

end HaltingLCS.NativeCodeFourierTickets

#print axioms HaltingLCS.NativeCodeFourierTickets.forPacket_polytime
#print axioms HaltingLCS.NativeCodeFourierTickets.forTable_polytime
#print axioms HaltingLCS.NativeCodeFourierTickets.packDraw_weight
#print axioms HaltingLCS.NativeCodeFourierTickets.forPacket_exact
#print axioms HaltingLCS.NativeCodeFourierTickets.packetWord_exact
#print axioms HaltingLCS.NativeCodeFourierTickets.forPacket_mass
#print axioms HaltingLCS.NativeCodeFourierTickets.forTable_mass
