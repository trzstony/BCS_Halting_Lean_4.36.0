module

public import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TableauTM0

open Turing
open Turing.TM0
set_option linter.style.whitespace false

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- A tape symbol and, at exactly the head position, the machine state. -/
abbrev Cell (Γ Λ : Type*) := Γ × Option Λ

def encodeCell (c : Cfg Γ Λ) (h i : ℤ) : Cell Γ Λ :=
  (c.Tape.nth (i-h), if i = h then some c.q else none)

def arrival (M : Machine Γ Λ) (target : Dir) (c : Cell Γ Λ) : Option Λ :=
  c.2.bind fun q =>
    match M q c.1 with
    | some (r, .move d) => by
      cases d <;> cases target
      · exact some r
      · exact none
      · exact none
      · exact some r
    | _ => none

/-- Update a cell using only its two neighbors. A genuine halting state
persists, so a finite accepting history can be padded with identical rows. -/
def nextCell (M : Machine Γ Λ) (l c r : Cell Γ Λ) : Cell Γ Λ :=
  match c.2 with
  | some q =>
    match M q c.1 with
    | none => c
    | some (q', .write a) => (a, some q')
    | some (_, .move _) => (c.1, none)
  | none => (c.1, (arrival M .right l).or (arrival M .left r))

def nextPosition (M : Machine Γ Λ) (c : Cfg Γ Λ) (h : ℤ) : ℤ :=
  match M c.q c.Tape.head with
  | some (_, .move .left) => h-1
  | some (_, .move .right) => h+1
  | _ => h

def latchedStep (M : Machine Γ Λ) (c : Cfg Γ Λ) : Cfg Γ Λ :=
  (TM0.step M c).getD c

omit [Inhabited Λ] in
theorem encodeCell_head (c : Cfg Γ Λ) (h : ℤ) :
    encodeCell c h h = (c.Tape.head, some c.q) := by
  simp [encodeCell, Tape.nth_zero]

/-- The exact Mathlib TM0 step is recovered on every column, with no
re-encoding of the input or assumption of a legal transition. -/
theorem nextCell_correct (M : Machine Γ Λ) (c : Cfg Γ Λ) (h i : ℤ) :
    nextCell M (encodeCell c h (i-1)) (encodeCell c h i) (encodeCell c h (i+1)) =
      encodeCell (latchedStep M c) (nextPosition M c h) i := by
  have decode (j : ℤ) (hj : j = h) : encodeCell c h j = (c.Tape.head, some c.q) :=
    hj ▸ encodeCell_head c h
  by_cases hi : i = h
  · subst i
    rw [encodeCell_head]
    cases ht : M c.q c.Tape.head with
    | none => simp [nextCell, ht, latchedStep, TM0.step, nextPosition, encodeCell_head]
    | some p =>
      obtain ⟨q, a⟩ := p
      cases a with
      | write b =>
        simp [nextCell, ht, latchedStep, TM0.step, nextPosition, encodeCell, Tape.write]
      | move d =>
        cases d <;>
          simp [nextCell, ht, latchedStep, TM0.step, nextPosition, encodeCell,
            Tape.move_left_nth, Tape.move_right_nth, show h ≠ h-1 by omega,
            show h ≠ h+1 by omega, Tape.nth_zero]
  · have hc : encodeCell c h i = (c.Tape.nth (i-h), none) := by simp [encodeCell, hi]
    rw [hc]
    have hl' : i-1 = h ↔ i = h+1 := by omega
    have hr' : i+1 = h ↔ i = h-1 := by omega
    have hl (d : Dir) :
        arrival M d (encodeCell c h (i-1)) =
          if i = h+1 then arrival M d (c.Tape.head, some c.q) else none := by
      by_cases eq : i-1 = h
      · rw [decode _ eq, ite_eq_left (hl'.1 eq)]
      · simp [encodeCell, eq, arrival, mt hl'.2 eq]
    have hr (d : Dir) :
        arrival M d (encodeCell c h (i+1)) =
          if i = h-1 then arrival M d (c.Tape.head, some c.q) else none := by
      by_cases eq : i+1 = h
      · rw [decode _ eq, ite_eq_left (hr'.1 eq)]
      · simp [encodeCell, eq, arrival, mt hr'.2 eq]
    simp only [nextCell, hl, hr]
    have hleft : i-(h-1)-1 = i-h := by omega
    have hright : i-(h+1)+1 = i-h := by omega
    cases ht : M c.q c.Tape.head with
    | none => simp [arrival, ht, latchedStep, TM0.step, nextPosition, encodeCell, hi]
    | some p =>
      obtain ⟨q, a⟩ := p
      cases a with
      | write b =>
        simp [arrival, ht, latchedStep, TM0.step, nextPosition, encodeCell, hi, Tape.write_nth,
          show i-h ≠ 0 by omega]
      | move d =>
        cases d <;>
          simp [arrival, ht, latchedStep, TM0.step, nextPosition, encodeCell,
            Tape.move_left_nth, Tape.move_right_nth, hleft, hright]

/-- A neighboring sentinel represents a head-free cell. Its tape symbol
is immaterial; only a neighbor carrying the head is read by the local rule. -/
def sentinel (c : Cell Γ Λ) (wall : Bool) : Cell Γ Λ :=
  if wall then (default, none) else c

omit [Inhabited Λ] in
theorem encodeCell_snd_ne (c : Cfg Γ Λ) (h i : ℤ) (hne : i ≠ h) :
    (encodeCell c h i).2 = none := by simp [encodeCell, hne]

theorem nextCell_sentinels (M : Machine Γ Λ) (l c r : Cell Γ Λ) (wl wr : Bool)
    (hl : wl = true → l.2 = none) (hr : wr = true → r.2 = none) :
    nextCell M (sentinel l wl) c (sentinel r wr) = nextCell M l c r := by
  have arr (u : Cell Γ Λ) (wall : Bool) (hu : wall = true → u.2 = none) (d : Dir) :
      arrival M d (sentinel u wall) = arrival M d u := by
    cases wall
    · rfl
    · simp [sentinel, arrival, hu rfl]
  cases hc : c.2
  · simp only [nextCell, hc, arr l wl hl, arr r wr hr]
  · simp only [nextCell, hc]

theorem nextCell_bounded (M : Machine Γ Λ) (c : Cfg Γ Λ) (lo hi h i : ℤ)
    (hh : lo ≤ h ∧ h ≤ hi) :
    nextCell M (sentinel (encodeCell c h (i-1)) (decide (i = lo)))
      (encodeCell c h i) (sentinel (encodeCell c h (i+1)) (decide (i = hi))) =
      encodeCell (latchedStep M c) (nextPosition M c h) i := by
  rw [nextCell_sentinels, nextCell_correct]
  · intro w
    have hw : i = lo := of_decide_eq_true w
    exact encodeCell_snd_ne c h _ (by omega)
  · intro w
    have hw : i = hi := of_decide_eq_true w
    exact encodeCell_snd_ne c h _ (by omega)

theorem init_symbol_nonnegative (input : List Γ) (i : ℕ) :
    (encodeCell (TM0.init (Λ := Λ) input) 0 i).1 = input.getD i default := by
  simp only [encodeCell, sub_zero, TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat,
    ListBlank.nth_mk, List.getD_default_eq_getI]

theorem init_symbol_negative (input : List Γ) (i : ℕ) :
    (encodeCell (TM0.init (Λ := Λ) input) 0 (Int.negSucc i)).1 = default := by
  simp [encodeCell, TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', Tape.nth, ListBlank.nth_mk]

/-- An active cell next to a sentinel may not move a head through it. -/
def noExit (M : Machine Γ Λ) (leftWall rightWall : Bool) (c : Cell Γ Λ) : Bool :=
  match c.2 with
  | none => true
  | some q =>
    match M q c.1 with
    | some (_, .move .left) => !leftWall
    | some (_, .move .right) => !rightWall
    | _ => true

def acceptingCell (M : Machine Γ Λ) (c : Cell Γ Λ) : Bool :=
  match c.2 with
  | none => true
  | some q => (M q c.1).isNone

theorem accepting_at_head (M : Machine Γ Λ) (c : Cfg Γ Λ) (h : ℤ) :
    acceptingCell M (encodeCell c h h) = true ↔ TM0.step M c = none := by
  rw [encodeCell_head]
  cases hc : M c.q c.Tape.head <;> simp [acceptingCell, TM0.step, hc]

theorem nextPosition_mem (M : Machine Γ Λ) (c : Cfg Γ Λ) (lo hi h : ℤ)
    (hin : lo ≤ h ∧ h ≤ hi)
    (guard : noExit M (decide (h = lo)) (decide (h = hi)) (encodeCell c h h) = true) :
    lo ≤ nextPosition M c h ∧ nextPosition M c h ≤ hi := by
  rw [encodeCell_head] at guard
  unfold nextPosition
  cases ht : M c.q c.Tape.head with
  | none => exact hin
  | some p =>
    obtain ⟨q, a⟩ := p
    cases a with
    | write b => exact hin
    | move d => cases d <;> simp [noExit, ht] at guard <;> dsimp <;> omega

/-- Iterating the padded step stays within the original reachability
relation: the extra steps are only repeats of the same halted state. -/
theorem reaches_latched_iterate (M : Machine Γ Λ) (c : Cfg Γ Λ) (n : ℕ) :
    StateTransition.Reaches (TM0.step M) c ((latchedStep M)^[n] c) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize h : (latchedStep M)^[n] c = t at ih ⊢
    cases hs : TM0.step M t with
    | none => simpa [latchedStep, hs] using ih
    | some u =>
      have hu : u ∈ TM0.step M t := by rw [hs]; simp
      rw [show latchedStep M t = u by simp [latchedStep, hs]]
      exact Relation.ReflTransGen.tail ih hu

theorem reaches_iff_latched_iterate (M : Machine Γ Λ) (c t : Cfg Γ Λ) :
    StateTransition.Reaches (TM0.step M) c t ↔ ∃ n, (latchedStep M)^[n] c = t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail u v _ hsv ih =>
      obtain ⟨n, hn⟩ := ih
      have ht : TM0.step M u = some v := Option.mem_def.mp hsv
      exact ⟨n+1, by rw [Function.iterate_succ_apply', hn]; simp [latchedStep, ht]⟩
  · rintro ⟨n, rfl⟩
    exact reaches_latched_iterate M c n

theorem terminal_iterate_iff_dom (M : Machine Γ Λ) (input : List Γ) :
    (∃ n, TM0.step M ((latchedStep M)^[n] (TM0.init input)) = none) ↔
      (TM0.eval M input).Dom := by
  change _ ↔ (StateTransition.eval (TM0.step M) (TM0.init input)).Dom
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, StateTransition.mem_eval.2 ⟨reaches_latched_iterate M _ n, hn⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨hr, hs⟩ := StateTransition.mem_eval.1 ht
    obtain ⟨n, rfl⟩ := (reaches_iff_latched_iterate M _ _).1 hr
    exact ⟨n, hs⟩

/-- Genuine termination allows arbitrarily many extra rows. -/
theorem terminal_iterate_pad (M : Machine Γ Λ) (c : Cfg Γ Λ) (n : ℕ)
    (h : TM0.step M ((latchedStep M)^[n] c) = none) (k : ℕ) :
    (latchedStep M)^[n+k] c = (latchedStep M)^[n] c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
    simp [latchedStep, h]

end Papers.LowTotalDegree.BCSHalting.TableauTM0
