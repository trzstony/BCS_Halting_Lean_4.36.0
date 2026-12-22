import NativeFreshRegisterPhysicalPath
import NativeAdaptiveHistorySlots

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeFreshRegister

open Matrix NativeSequentialUnitaryDensity NativeAdaptiveTranscript
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators
noncomputable section

variable {d E : Type*} [Fintype d] [DecidableEq d] [Fintype E] [DecidableEq E]

abbrev Clock (V : Verifier) (w : Input) := Fin (V.rounds w + 1)

def rankSlot (V : Verifier) (w : Input) (k : ℕ) : Clock V w :=
  ⟨k % (V.rounds w + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def localRank (h : ℕ) : ℕ :=
  (((Encodable.decode (α := ℕ × History × ℕ) h).map fun q => q.2.1.length).getD 0)

def rankFrame (V : Verifier) (w : Input) (fixed : Clock V w) (k : ℕ) :
    ReadoutMemory d (Clock V w) E (V.answerCount w) ≃
      ReadoutMemory d (Clock V w) E (V.answerCount w) :=
  if k = 0 then Equiv.refl _ else readoutSwap fixed (rankSlot V w (k-1))

theorem rankFrame_succ (V : Verifier) (w : Input) (fixed : Clock V w) (k : ℕ) :
    rankFrame (d := d) (E := E) V w fixed (k+1) = readoutSwap fixed (rankSlot V w k) := by
  simp [rankFrame]

def GoodEvent (V : Verifier) (w : Input) (e : NativeAdaptiveTranscript.Event) : Prop :=
  e.2.1 < V.provers w ∧ e.2.2 < V.answerCount w

def tagAt (V : Verifier) (w : Input) (e : NativeAdaptiveTranscript.Event) (h : GoodEvent V w e) :
    TaggedPublic V w (Clock V w) :=
  ((⟨e.2.1,h.1⟩,rankSlot V w (localRank e.1)),e.1,⟨e.2.2,h.2⟩)

def taggedPartial (V : Verifier) (w : Input) (p : Prefix) : (k : ℕ) →
    (∀ i < k, GoodEvent V w (V.event p i)) → List (TaggedPublic V w (Clock V w))
  | 0,_ => []
  | k+1,h => tagAt V w (V.event p k) (h k (Nat.lt_succ_self _)) ::
      taggedPartial V w p k (fun i hi => h i (hi.trans (Nat.lt_succ_self _)))

theorem taggedPartial_forgets (V : Verifier) (w : Input) (p : Prefix) (k : ℕ)
    (h : ∀ i < k, GoodEvent V w (V.event p i)) :
    forgetSlots (taggedPartial V w p k h) = V.partialPath p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [taggedPartial, V.partialPath_succ]
    simp only [forgetSlots,List.map_cons,tagAt]
    exact congrArg (List.cons _) (ih _)

theorem taggedPartial_frame (V : Verifier) (w : Input) (p : Prefix) (fixed : Clock V w)
    (U : ℕ → Matrix (d × (Fin (V.answerCount w) × E)) (d × (Fin (V.answerCount w) × E)) ℂ)
    (k : ℕ) (hk : k ≤ p.2.2.length) (h : ∀ i < k, GoodEvent V w (V.event p i))
    (q : Fin (V.provers w)) :
    pathFrame (fun _ => Equiv.refl _) (physicalGates fixed U (taggedPartial V w p k h)) q =
      rankFrame V w fixed (V.slots p k q.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' := (Nat.le_succ k).trans hk
    have he := V.event_history_slot p k hk'
    have hr : localRank (V.event p k).1 = V.slots p k (V.event p k).2.1 := by
      rw [localRank,he]
      rfl
    rw [taggedPartial,V.slots_succ]
    simp only [physicalGates,List.map_cons,pathFrame,tagAt]
    by_cases hq : q.val = (V.event p k).2.1
    · have hq' : q = ⟨(V.event p k).2.1,(h k (Nat.lt_succ_self _)).1⟩ := Fin.ext hq
      subst q
      simp only [Function.update_self, hr, ite_true, rankFrame_succ]
    · have hq' : q ≠ ⟨(V.event p k).2.1,(h k (Nat.lt_succ_self _)).1⟩ :=
        fun hh => hq (congrArg Fin.val hh)
      simp only [Function.update_of_ne hq', Ne.symm hq, ite_false, Nat.add_zero]
      exact ih hk' _

theorem taggedPartial_coherent (V : Verifier) (w : Input) (p : Prefix) (fixed : Clock V w)
    (U : ℕ → Matrix (d × (Fin (V.answerCount w) × E)) (d × (Fin (V.answerCount w) × E)) ℂ)
    (k : ℕ) (hk : k ≤ p.2.2.length) (h : ∀ i < k, GoodEvent V w (V.event p i)) :
    CoherentFrames V w fixed (fun t => rankSlot V w (localRank t))
      (fun t => rankFrame V w fixed (localRank t)) U (taggedPartial V w p k h) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have hk' := (Nat.le_succ k).trans hk
    have he := V.event_history_slot p k hk'
    have hr : localRank (V.event p k).1 = V.slots p k (V.event p k).2.1 := by
      rw [localRank,he]
      rfl
    rw [taggedPartial]
    refine ⟨rfl,?_,ih hk' _⟩
    rw [taggedPartial_frame V w p fixed U k hk']
    simp only [hr]

theorem taggedPartial_slot_lt (V : Verifier) (w : Input) (p : Prefix)
    (k : ℕ) (hk : k ≤ p.2.2.length) (hr : k ≤ V.rounds w)
    (h : ∀ i < k, GoodEvent V w (V.event p i))
    (e : TaggedPublic V w (Clock V w)) (he : e ∈ taggedPartial V w p k h) :
    e.1.2.val < V.slots p k e.1.1.val := by
  induction k with
  | zero => simp [taggedPartial] at he
  | succ k ih =>
    have hk' := (Nat.le_succ k).trans hk
    have hr' := (Nat.le_succ k).trans hr
    rw [taggedPartial,List.mem_cons] at he
    rcases he with he|he
    · subst e
      have hh := V.event_history_slot p k hk'
      simp only [tagAt,rankSlot,localRank,hh,Option.getD_some]
      rw [Nat.mod_eq_of_lt ((V.slots_le p k _).trans_lt (Nat.lt_succ_of_le hr')),
        V.slots_succ]
      simp
    · exact (ih hk' hr' _ he).trans_le (by rw [V.slots_succ]; exact Nat.le_add_right ..)

theorem taggedPartial_fresh (V : Verifier) (w : Input) (p : Prefix)
    (k : ℕ) (hk : k ≤ p.2.2.length) (hr : k ≤ V.rounds w)
    (h : ∀ i < k, GoodEvent V w (V.event p i)) :
    ((taggedPartial V w p k h).map Prod.fst).Nodup := by
  induction k with
  | zero => simp [taggedPartial]
  | succ k ih =>
    have hk' := (Nat.le_succ k).trans hk
    have hr' := (Nat.le_succ k).trans hr
    rw [taggedPartial,List.map_cons,List.nodup_cons]
    refine ⟨fun hm => ?_,ih hk' hr' _⟩
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hm
    have hlt := taggedPartial_slot_lt V w p k hk' hr' _ e he
    rw [heq] at hlt
    have hh := V.event_history_slot p k hk'
    simp only [tagAt,rankSlot,localRank,hh,Option.getD_some] at hlt
    rw [Nat.mod_eq_of_lt ((V.slots_le p k _).trans_lt (Nat.lt_succ_of_le hr'))] at hlt
    exact Nat.lt_irrefl _ hlt

end
end HaltingLCS.NativeFreshRegister
#print axioms HaltingLCS.NativeFreshRegister.taggedPartial_coherent
#print axioms HaltingLCS.NativeFreshRegister.taggedPartial_fresh
