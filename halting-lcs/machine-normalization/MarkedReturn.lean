import Papers.LowTotalDegree.BCSHalting.TableauRectangle
import Mathlib.Tactic

/-! A write-preserved left-end marker and verified TM0 return sweep. -/

namespace HaltingLCS.MarkedReturn

open Turing
open Papers.LowTotalDegree.BCSHalting.TableauTM0

abbrev Symbol (Γ : Type*) := Bool × Γ × Γ

def leftMark {Γ : Type*} [Inhabited Γ] : Symbol Γ := (true, default, default)

section TapeCoordinates

variable {S : Type*} [Inhabited S]

def read (T : Tape S) (p i : ℤ) : S := T.nth (i - p)

@[simp]
theorem read_head (T : Tape S) (p : ℤ) : read T p p = T.head := by
  rw [read, sub_self, Tape.nth_zero]

@[simp]
theorem read_move_left (T : Tape S) (p i : ℤ) :
    read (T.move .left) (p - 1) i = read T p i := by
  simp only [read, Tape.move_left_nth]
  rw [show i - (p - 1) - 1 = i - p by omega]

@[simp]
theorem read_move_right (T : Tape S) (p i : ℤ) :
    read (T.move .right) (p + 1) i = read T p i := by
  simp only [read, Tape.move_right_nth]
  rw [show i - (p + 1) + 1 = i - p by omega]

theorem read_write (T : Tape S) (p i : ℤ) (a : S) :
    read (T.write a) p i = if i = p then a else read T p i := by
  simp only [read, Tape.write_nth, sub_eq_zero]

end TapeCoordinates

section Marker

variable {Γ : Type*} [Inhabited Γ]

def MarkerAt (T : Tape (Symbol Γ)) (p : ℤ) : Prop :=
  ∀ i : ℤ, (read T p i).1 = decide (i = 0)

theorem MarkerAt.head {T : Tape (Symbol Γ)} {p : ℤ} (hm : MarkerAt T p) :
    T.head.1 = decide (p = 0) := by simpa only [read_head] using hm p

theorem MarkerAt.move_left {T : Tape (Symbol Γ)} {p : ℤ} (hm : MarkerAt T p) :
    MarkerAt (T.move .left) (p - 1) := fun i => by simpa only [read_move_left] using hm i

theorem MarkerAt.move_right {T : Tape (Symbol Γ)} {p : ℤ} (hm : MarkerAt T p) :
    MarkerAt (T.move .right) (p + 1) := fun i => by simpa only [read_move_right] using hm i

theorem MarkerAt.write {T : Tape (Symbol Γ)} {p : ℤ} (hm : MarkerAt T p)
    (s : Symbol Γ) (hs : s.1 = T.head.1) : MarkerAt (T.write s) p := by
  intro i
  rw [read_write]
  split_ifs with hi
  · subst i
    exact hs.trans hm.head
  · exact hm i

theorem marked_init : MarkerAt (Tape.mk₁ [leftMark (Γ := Γ)]) 0 := by
  intro i
  simp only [read, sub_zero]
  cases i with
  | ofNat n =>
    have h := init_symbol_nonnegative (Λ := Unit) [leftMark (Γ := Γ)] n
    change (Tape.mk₁ [leftMark (Γ := Γ)]).nth (n : ℤ) = _ at h
    change ((Tape.mk₁ [leftMark (Γ := Γ)]).nth (n : ℤ)).1 = decide ((n : ℤ) = 0)
    rw [h]
    cases n <;> rfl
  | negSucc n =>
    have h := init_symbol_negative (Λ := Unit) [leftMark (Γ := Γ)] n
    change (Tape.mk₁ [leftMark (Γ := Γ)]).nth (Int.negSucc n) = _ at h
    rw [h]
    rfl

end Marker

section Step

variable {S Q : Type*} [Inhabited S] [Inhabited Q]

abbrev Positioned (S Q : Type*) [Inhabited S] := TM0.Cfg S Q × ℤ

def step (M : TM0.Machine S Q) (c : Positioned S Q) : Option (Positioned S Q) :=
  (TM0.step M c.1).map fun c' => (c', nextPosition M c.1 c.2)

def advance (M : TM0.Machine S Q) (c : Positioned S Q) : Positioned S Q :=
  (step M c).getD c

def SafeStep (M : TM0.Machine S Q) (a b : Positioned S Q) : Prop :=
  step M a = some b ∧ 0 ≤ a.2 ∧ 0 ≤ b.2

abbrev SafeReach (M : TM0.Machine S Q) := Relation.ReflTransGen (SafeStep M)

theorem advance_some {M : TM0.Machine S Q} {a b : Positioned S Q}
    (h : step M a = some b) : advance M a = b := by rw [advance, h]; rfl

theorem advance_sim (M : TM0.Machine S Q) (p : ℤ) (c : TM0.Cfg S Q) :
    advance M (c,p) = (latchedStep M c, nextPosition M c p) := by
  cases h : TM0.step M c with
  | none =>
    have hh : M c.q c.Tape.head = none := by
      rcases c with ⟨q, T⟩
      simpa only [TM0.step, Option.map_eq_none_iff] using h
    simp only [advance, step, latchedStep, h, Option.map_none, Option.getD_none,
      nextPosition, hh]
  | some d =>
    simp only [advance, step, latchedStep, h, Option.map_some, Option.getD_some]

theorem init_iterate (M : TM0.Machine S Q) (input : List S) (t : ℕ) :
    (advance M)^[t] (TM0.init input, 0) = (history M input t, headHistory M input 0 t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, advance_sim, history_succ]
    rfl

theorem safeReach_iterate {M : TM0.Machine S Q} {a b : Positioned S Q}
    (ha : 0 ≤ a.2) (h : SafeReach M a b) :
    ∃ n : ℕ, (advance M)^[n] a = b ∧ ∀ t ≤ n, 0 ≤ ((advance M)^[t] a).2 := by
  induction h with
  | refl =>
    refine ⟨0, rfl, fun t ht => ?_⟩
    have he : t = 0 := by omega
    subst t
    exact ha
  | @tail b d _ hbd ih =>
    obtain ⟨n, hn, hsafe⟩ := ih
    have hd : (advance M)^[n + 1] a = d := by
      rw [Function.iterate_succ_apply', hn, advance_some hbd.1]
    refine ⟨n + 1, hd, fun t ht => ?_⟩
    by_cases hn' : t ≤ n
    · exact hsafe t hn'
    · have he : t = n + 1 := by omega
      rw [he, hd]
      exact hbd.2.2

end Step

section Return

variable {Γ Q : Type*} [Inhabited Γ] [Inhabited Q]

/-- A return state scans left and changes state at the marker via a no-op write. -/
def sweep (src dst : Q) (a : Symbol Γ) : Option (Q × TM0.Stmt (Symbol Γ)) :=
  if a.1 then some (dst, .write a) else some (src, .move .left)

theorem sweep_to_marker (M : TM0.Machine (Symbol Γ) Q) (src dst : Q)
    (hsweep : ∀ a, M src a = sweep src dst a)
    (p : ℕ) (T : Tape (Symbol Γ)) (hm : MarkerAt T p) :
    ∃ U : Tape (Symbol Γ), SafeReach M (⟨src, T⟩, (p : ℤ)) (⟨dst, U⟩, 0) ∧
      ∀ i, read U 0 i = read T p i := by
  induction p generalizing T with
  | zero =>
    have hm₀ : T.head.1 = true := hm.head.trans rfl
    refine ⟨T, Relation.ReflTransGen.single ⟨?_, le_rfl, le_rfl⟩, fun _ => rfl⟩
    simp only [step, TM0.step, nextPosition, hsweep, sweep, hm₀, ↓reduceIte,
      Option.map_some, Tape.write_self, Nat.cast_zero]
  | succ p ih =>
    have hpcast : ((p + 1 : ℕ) : ℤ) - 1 = p := by omega
    have hmp : MarkerAt (T.move .left) p := hpcast ▸ hm.move_left
    obtain ⟨U, hrun, hread⟩ := ih (T.move .left) hmp
    have hm₁ : T.head.1 = false := hm.head.trans (decide_eq_false (by omega))
    have hst : SafeStep M (⟨src, T⟩, ((p + 1 : ℕ) : ℤ)) (⟨src, T.move .left⟩, (p : ℤ)) := by
      refine ⟨?_, by omega, by omega⟩
      simp only [step, TM0.step, nextPosition, hsweep, sweep, hm₁, Bool.false_eq_true,
        ↓reduceIte, Option.map_some, hpcast]
    refine ⟨U, (Relation.ReflTransGen.single hst).trans hrun, fun i => (hread i).trans ?_⟩
    rw [← hpcast, read_move_left]

end Return
end HaltingLCS.MarkedReturn

#print axioms HaltingLCS.MarkedReturn.marked_init
#print axioms HaltingLCS.MarkedReturn.init_iterate
#print axioms HaltingLCS.MarkedReturn.safeReach_iterate
#print axioms HaltingLCS.MarkedReturn.sweep_to_marker
