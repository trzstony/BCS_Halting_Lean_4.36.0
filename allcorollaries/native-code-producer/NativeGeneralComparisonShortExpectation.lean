import NativeKernelPacketTable
import NativeCVYOccurrenceLaw
import Mathlib.Algebra.BigOperators.Expect

/-! The numerical short-view packet law averages over ordered slots.
Repeated names remain separate summands. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000

namespace HaltingLCS.NativeGeneralComparison

open NativeKernelPacketTable (shortPackets questionView)
open NativeLegalViewPackets (CoefficientView viewPacket computeView makeViewPackets viewPackets_slots
  viewPackets_length)
open NativeCVYOccurrenceLaw (expectation mass)
open NativeCodeFourierTickets (Packet)
open NativeCodeFourierTickets (Matrices)
open scoped BigOperators

noncomputable section

abbrev ShortCore := (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × Matrices

def shortPacket (b : ℕ → ℕ) (v : CoefficientView) (i : Fin v.2.2.1.length) : Packet :=
  viewPacket (computeView (questionView b v),b (v.2.2.1.get i),i.val)

def shortCore (p : Packet) : ShortCore := (p.1,p.2.1,p.2.2.1)

theorem packets_eq_ofFn (b : ℕ → ℕ) (v : CoefficientView) :
    makeViewPackets (questionView b v) = List.ofFn (shortPacket b v) := by
  have ht : (computeView (questionView b v)).2.2.1.length = v.2.2.1.length := by
    simp only [computeView,questionView,List.length_map]
  apply List.ext_getElem
  · simp only [makeViewPackets,viewPackets_length,ht,List.length_ofFn]
  · intro i hi hj
    let j : Fin v.2.2.1.length := ⟨i,by simpa only [List.length_ofFn] using hj⟩
    let k : Fin (computeView (questionView b v)).2.2.1.length := Fin.cast ht.symm j
    rw [List.getElem_ofFn]
    refine (viewPackets_slots (computeView (questionView b v)) k).trans ?_
    simp only [shortPacket,k,j,Fin.val_cast,computeView,questionView,List.getElem_map,List.get_eq_getElem]
    rfl

theorem short_packet_mass (b : ℕ → ℕ) (v : CoefficientView) (i : Fin v.2.2.1.length) :
    mass (shortPacket b v i).2.2.2 = mass v.2.2.2.2 / 2 / v.2.2.1.length := by
  simp only [shortPacket,viewPacket,questionView,computeView,mass,List.length_map,
    Nat.cast_mul,Nat.cast_ofNat,div_div,mul_assoc]

theorem short_slots_expectation (b : ℕ → ℕ) (v : CoefficientView) (f : ShortCore → ℝ) :
    expectation ((makeViewPackets (questionView b v)).map (fun p => (shortCore p,p.2.2.2))) f =
      mass v.2.2.2.2 * (𝔼 j : Fin v.2.2.1.length, f (shortCore (shortPacket b v j))) / 2 := by
  simp only [packets_eq_ofFn,expectation,List.map_ofFn,Function.comp_apply,List.sum_ofFn,
    short_packet_mass,← Finset.mul_sum,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  ring

theorem short_packets_expectation (b : ℕ → ℕ) (vs : List CoefficientView) (f : ShortCore → ℝ) :
    expectation ((shortPackets b vs).map (fun p => (shortCore p,p.2.2.2))) f =
      expectation (vs.map (fun v => (v,v.2.2.2.2)))
        (fun v => 𝔼 j : Fin v.2.2.1.length, f (shortCore (shortPacket b v j))) / 2 := by
  induction vs with
  | nil => simp [expectation,shortPackets]
  | cons v vs ih =>
    have h := short_slots_expectation b v f
    simp only [expectation,shortPackets,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,Function.comp_apply] at ih h ⊢
    rw [h, ih]
    ring

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.packets_eq_ofFn
#print axioms HaltingLCS.NativeGeneralComparison.short_packets_expectation
