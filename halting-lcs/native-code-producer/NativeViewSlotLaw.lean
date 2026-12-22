import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Occurrence-level rational mixture for the CVY pointed-bit law.
Repeated hidden slots keep their individual weight; there is no denominator
clearing, deduplication, or need to merge colliding Bob names. -/
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace HaltingLCS.NativeViewSlotLaw

open Turing.MultiTapeTM ComputableInPolyTime
abbrev Fraction := ℕ × ℕ
def encFrac : Fraction ↪ List Bool := encPair encNat encNat
def value (x : Fraction) : ℚ := (x.1 : ℚ) / x.2

abbrev BitTicket := ℕ × Fraction
abbrev ViewTicket := List ℕ × Fraction
abbrev Input := List BitTicket × List ViewTicket

def encBitTicket : BitTicket ↪ List Bool := encPair encNat encFrac
def encViewTicket : ViewTicket ↪ List Bool := encPair (encList encNat) encFrac
def encInput : Input ↪ List Bool := encPair (encList encBitTicket) (encList encViewTicket)

def halfInput (x : BitTicket) : BitTicket := (x.1,(x.2.1,2*x.2.2))
def halfSlots (r : ViewTicket) : List BitTicket :=
  r.1.map fun b => (b,(r.2.1,2*r.1.length*r.2.2))

def mixture (x : Input) : List BitTicket :=
  x.1.map halfInput ++ x.2.flatMap halfSlots

theorem halfInput_polytime : ComputableInPolyTime halfInput encBitTicket encBitTicket := by
  have h : ComputableInPolyTime (id : BitTicket → BitTicket) encBitTicket encBitTicket := id'
  exact h.fst'.prod (h.snd'.fst'.prod (binary_mul' (const 2) h.snd'.snd'))

theorem halfSlots_polytime :
    ComputableInPolyTime halfSlots encViewTicket (encList encBitTicket) := by
  let e := encPair encViewTicket encNat
  have h : ComputableInPolyTime (id : ViewTicket → ViewTicket) encViewTicket encViewTicket := id'
  have hv := fst encViewTicket encNat
  have hs := snd encViewTicket encNat
  have hn := unary_to_binary.comp ((length_list encNat).comp h.fst')
  have hw := h.snd'
  have hw' : ComputableInPolyTime (fun r : ViewTicket => (r.2.1, 2*r.1.length*r.2.2))
      encViewTicket encFrac :=
    hw.fst'.prod (binary_mul' (binary_mul' (const 2) hn) hw.snd')
  exact mapWithInput h.fst' (hs.prod (hw'.comp hv))

theorem mixture_polytime : ComputableInPolyTime mixture encInput (encList encBitTicket) := by
  have h : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  have hμ := mapWithInput (f := fun (_ : Input) t => halfInput t) h.fst'
    (halfInput_polytime.comp (snd encInput encBitTicket))
  have hp := flatMapWithInput (f := fun (_ : Input) t => halfSlots t) h.snd'
    (halfSlots_polytime.comp (snd encInput encViewTicket))
  exact listAppend' hμ hp

def expectation (x : List BitTicket) (f : ℕ → ℚ) : ℚ :=
  (x.map fun t => value t.2 * f t.1).sum

private theorem halfInput_value (t : BitTicket) :
    value (halfInput t).2 = value t.2 / 2 := by
  simp only [halfInput, value, Nat.cast_mul, Nat.cast_ofNat, div_div]
  rw [mul_comm]

private theorem uniform_value (r : ViewTicket) :
    value (r.2.1, 2*r.1.length*r.2.2) = (value r.2 / r.1.length) / 2 := by
  simp only [value, Nat.cast_mul, Nat.cast_ofNat, div_div]
  congr 1
  ring

private theorem half_expectation (l : List BitTicket) (f : ℕ → ℚ) :
    expectation (l.map halfInput) f = expectation l f / 2 := by
  induction l with
  | nil => simp [expectation]
  | cons t l ih =>
    unfold expectation at ih ⊢
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, halfInput_value]
    change value t.2 / 2 * f t.1 + (List.map (fun t => value t.2 * f t.1) l).sum / 2 = _
    ring

private theorem slot_expectation (r : ViewTicket) (f : ℕ → ℚ) :
    expectation (halfSlots r) f = (value r.2 * ((r.1.map f).sum / r.1.length)) / 2 := by
  simp only [expectation, halfSlots, List.map_map, Function.comp_def]
  rw [List.sum_map_mul_left, uniform_value]
  ring

private theorem concatenated_slot_expectation (l : List ViewTicket) (f : ℕ → ℚ) :
    expectation (l.flatMap halfSlots) f =
      (l.map (fun r => value r.2 * ((r.1.map f).sum / r.1.length))).sum / 2 := by
  induction l with
  | nil => simp [expectation]
  | cons r l ih =>
    have h := slot_expectation r f
    unfold expectation at ih h ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, h, ih, List.map_cons, List.sum_cons]
    ring

theorem mixture_exact (x : Input) (f : ℕ → ℚ) :
    expectation (mixture x) f =
      ((x.1.map (fun t => value t.2 * f t.1)).sum +
       (x.2.map (fun r => value r.2 * ((r.1.map f).sum / r.1.length))).sum)/2 := by
  have hu := half_expectation x.1 f
  have hs := concatenated_slot_expectation x.2 f
  unfold expectation at hu hs ⊢
  rw [mixture, List.map_append, List.sum_append, hu, hs]
  ring

end HaltingLCS.NativeViewSlotLaw

#print axioms HaltingLCS.NativeViewSlotLaw.mixture_polytime
#print axioms HaltingLCS.NativeViewSlotLaw.mixture_exact
