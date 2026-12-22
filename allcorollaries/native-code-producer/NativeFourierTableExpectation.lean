import NativePacketMaskExpectation
import NativeCodeJoinedEmitter

/-! The actual assembled Fourier branch is an occurrence sum over
ordered packets and their complete masks. No row or mask is deduplicated
by the catalogue lookup or by scoping. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
namespace HaltingLCS.NativeCodeFourierTickets

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeRootMassArithmetic (value)
open HaltingLCS.NativeCodeMaskDraws (totalWidth)
open scoped BigOperators

noncomputable section

def PacketCost (c : NativeCodeFourierWords.Word → ℚ) (p : Packet) : ℚ :=
  value p.2.2.2 *
    (∑ a : MaskTriple p.2.1, c (packDraw
      (p,spell p.2.1 a,1,2 ^ totalWidth p.2.1)).1) / (2 ^ totalWidth p.2.1 : ℕ)

theorem forTable_cost (c : NativeCodeFourierWords.Word → ℚ) (t : List Packet)
    (h : ∀ p ∈ t, 2 ^ totalWidth p.2.1 ≤ p.2.1.1) :
    ((forTable t).map (fun a => value a.2 * c a.1)).sum = (t.map (PacketCost c)).sum := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    have hp := h p (List.mem_cons_self ..)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [forTable,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ht ⊢
    simp only [ht,forPacket_cost p hp,PacketCost]

/-- Membership is exposed as a concrete packet and a concrete full mask,
so the positive mass and word support certificates do not depend on
inverting a repeated row in the emitted list. -/
theorem forTable_mem_pack (t : List Packet)
    (h : ∀ p ∈ t, 2 ^ totalWidth p.2.1 ≤ p.2.1.1)
    (a : Ticket) (ha : a ∈ forTable t) :
    ∃ p ∈ t, ∃ m : MaskTriple p.2.1,
      a = packDraw (p,spell p.2.1 m,1,2 ^ totalWidth p.2.1) := by
  change a ∈ t.flatMap forPacket at ha
  obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp ha
  have hb := h p hp
  rw [forPacket_exact p hb] at ha
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ha
  let u : {x // x ∈ HaltingLCS.NativeCodeMaskDraws.grid p.2.1} := ⟨m,hm⟩
  let x := (spellEquiv p.2.1 hb).symm u
  have hx : spell p.2.1 x = m :=
    congrArg Subtype.val ((spellEquiv p.2.1 hb).apply_symm_apply u)
  exact ⟨p,hp,x,by rw [hx]; simp only [packDraw,Nat.mul_one]⟩

theorem forTable_pos (t : List Packet)
    (h : ∀ p ∈ t, 2 ^ totalWidth p.2.1 ≤ p.2.1.1)
    (hpos : ∀ p ∈ t, 0 < value p.2.2.2) (a : Ticket) (ha : a ∈ forTable t) :
    0 < value a.2 := by
  obtain ⟨p,hp,m,rfl⟩ := forTable_mem_pack t h a ha
  rw [packDraw_weight]
  apply mul_pos (hpos p hp)
  unfold value
  positivity

end
end HaltingLCS.NativeCodeFourierTickets

namespace HaltingLCS.NativeCodeJoinedEmitter

open HaltingLCS.NativeCodeFourierTickets (PacketCost forTable_cost)
open HaltingLCS.NativeCodeMaskDraws (totalWidth)
open HaltingLCS.NativeCodeScopedTags (identifyWord scopeWord)
open HaltingLCS.NativeCodeWeightedJoin (expect)

noncomputable section

theorem codeRows_fourier_expect (p : RootPacket) (c : HaltingLCS.NativeCodeScopedTags.Word → ℚ)
    (h : ∀ q ∈ p.2.2.2, 2 ^ totalWidth q.2.1 ≤ q.2.1.1) :
    expect c (codeRows p).1 =
      (p.2.2.2.map (PacketCost (fun w => c (scopeWord (p.1,identifyWord (p.2.1,w)))))).sum := by
  simp only [codeRows,scopeRows,identifyRows,expect,List.map_map,Function.comp_def]
  exact forTable_cost (fun w => c (scopeWord (p.1,identifyWord (p.2.1,w)))) p.2.2.2 h

end
end HaltingLCS.NativeCodeJoinedEmitter

#print axioms HaltingLCS.NativeCodeJoinedEmitter.codeRows_fourier_expect
