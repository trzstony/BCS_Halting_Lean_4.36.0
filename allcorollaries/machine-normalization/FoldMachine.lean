import MarkedReturn
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Executable folding for arbitrary two-way TM0. Positions i and -(i+1) are
two tracks at physical cell i. A turn at the fold is a no-op write, rather
than a physical step off the left end. -/

namespace HaltingLCS.FoldMachine

open Turing
open HaltingLCS.MarkedReturn
open Papers.LowTotalDegree.BCSHalting.TableauTM0

def sourcePos (neg : Bool) (p : ℤ) : ℤ := if neg then -p - 1 else p

def physPos (i : ℤ) : ℤ := if i < 0 then -i - 1 else i

def side (i : ℤ) : Bool := decide (i < 0)

theorem phys_nonneg (i : ℤ) : 0 ≤ physPos i := by
  unfold physPos
  split <;> omega

theorem source_phys (i : ℤ) : sourcePos (side i) (physPos i) = i := by
  by_cases hi : i < 0 <;> simp [sourcePos, side, physPos, hi]

theorem phys_source (neg : Bool) (p : ℤ) (hp : 0 ≤ p) :
    physPos (sourcePos neg p) = p := by
  have hn : -p - 1 < 0 := by omega
  cases neg <;> simp [sourcePos, physPos, hp.not_gt, hn]

theorem side_source (neg : Bool) (p : ℤ) (hp : 0 ≤ p) :
    side (sourcePos neg p) = neg := by
  have hn : -p - 1 < 0 := by omega
  cases neg <;> simp [sourcePos, side, hp.not_gt, hn]

def track {Γ : Type*} (neg : Bool) (a : Symbol Γ) : Γ :=
  if neg then a.2.2 else a.2.1

def put {Γ : Type*} (neg : Bool) (v : Γ) (a : Symbol Γ) : Symbol Γ :=
  (a.1, if neg then a.2.1 else v, if neg then v else a.2.2)

theorem put_marker {Γ : Type*} (neg : Bool) (v : Γ) (a : Symbol Γ) :
    (put neg v a).1 = a.1 := rfl

@[simp]
theorem track_put {Γ : Type*} (neg : Bool) (v : Γ) (a : Symbol Γ) :
    track neg (put neg v a) = v := by cases neg <;> rfl

theorem track_put_other {Γ : Type*} {neg neg' : Bool} (h : neg' ≠ neg) (v : Γ)
    (a : Symbol Γ) : track neg' (put neg v a) = track neg' a := by
  cases neg <;> cases neg' <;> simp_all [track, put]

/-- How a single simulated head movement changes track and physical position. -/
def foldMove (neg : Bool) (d : Dir) (atMark : Bool) : Bool × Option Dir :=
  match neg, d with
  | false, .right => (false, some .right)
  | true, .left => (true, some .right)
  | false, .left => if atMark then (true, none) else (false, some .left)
  | true, .right => if atMark then (false, none) else (true, some .left)

def shift (d : Dir) (p : ℤ) : ℤ :=
  match d with
  | .left => p - 1
  | .right => p + 1

def shifted (d : Option Dir) (p : ℤ) : ℤ := (d.map fun t => shift t p).getD p

def moveTape {S : Type*} [Inhabited S] (d : Option Dir) (T : Tape S) : Tape S :=
  (d.map fun t => T.move t).getD T

def motionStmt {S : Type*} (d : Option Dir) (a : S) : TM0.Stmt S :=
  match d with
  | none => .write a
  | some d => .move d

theorem foldMove_spec (neg : Bool) (d : Dir) (p : ℤ) (hp : 0 ≤ p) :
    let A := foldMove neg d (decide (p = 0))
    0 ≤ shifted A.2 p ∧ sourcePos A.1 (shifted A.2 p) = shift d (sourcePos neg p) := by
  by_cases hz : p = 0 <;>
    cases neg <;> cases d <;> simp [foldMove, shifted, shift, sourcePos, hz] <;> omega

theorem abs_read_moveTape {S : Type*} [Inhabited S]
    (d : Option Dir) (T : Tape S) (p i : ℤ) :
    read (moveTape d T) (shifted d p) i = read T p i := by
  rcases d with (_ | d)
  · rfl
  · cases d <;> exact (show _ from by simp [moveTape, shifted, shift])

section Simulation

variable {Γ Λ Q : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited Q]

/-- Physical origin, and source tape semantics on both tracks. -/
structure Represents (c : TM0.Cfg Γ Λ) (neg : Bool) (p : ℤ) (T : Tape (Symbol Γ)) : Prop where
  safe : 0 ≤ p
  marked : MarkerAt T p
  contents : ∀ i : ℤ, read c.Tape (sourcePos neg p) i =
    track (side i) (read T p (physPos i))

omit [Inhabited Λ] in
theorem Represents.head {c : TM0.Cfg Γ Λ} {neg : Bool} {p : ℤ} {T : Tape (Symbol Γ)}
    (h : Represents c neg p T) : c.Tape.head = track neg T.head := by
  simpa only [read_head, side_source neg p h.safe, phys_source neg p h.safe] using
    h.contents (sourcePos neg p)

omit [Inhabited Λ] in
theorem Represents.write {c : TM0.Cfg Γ Λ} {neg : Bool} {p : ℤ} {T : Tape (Symbol Γ)}
    (h : Represents c neg p T) (q : Λ) (v : Γ) :
    Represents ⟨q, c.Tape.write v⟩ neg p (T.write (put neg v T.head)) := by
  refine ⟨h.safe, h.marked.write _ rfl, fun i => ?_⟩
  change read (c.Tape.write v) (sourcePos neg p) i =
    track (side i) (read (T.write (put neg v T.head)) p (physPos i))
  rw [read_write, read_write]
  by_cases hi : i = sourcePos neg p
  · subst i
    simp only [phys_source neg p h.safe, side_source neg p h.safe, ite_true, track_put]
  · rw [ite_eq_right hi]
    by_cases hh : physPos i = p
    · have hside : side i ≠ neg := by
        intro hs
        apply hi
        rw [← hh, ← hs, source_phys]
      rw [ite_eq_left hh, track_put_other hside, h.contents i, hh, read_head]
    · rw [ite_eq_right hh, h.contents i]

omit [Inhabited Λ] in
theorem Represents.move {c : TM0.Cfg Γ Λ} {neg : Bool} {p : ℤ} {T : Tape (Symbol Γ)}
    (h : Represents c neg p T) (q : Λ) (d : Dir) :
    let A := foldMove neg d T.head.1
    Represents ⟨q, c.Tape.move d⟩ A.1 (shifted A.2 p) (moveTape A.2 T) := by
  let A := foldMove neg d T.head.1
  obtain ⟨hp, hpos⟩ : 0 ≤ shifted A.2 p ∧
      sourcePos A.1 (shifted A.2 p) = shift d (sourcePos neg p) := by
    simpa only [A, h.marked.head] using foldMove_spec neg d p h.safe
  have hmark : MarkerAt (moveTape A.2 T) (shifted A.2 p) := by
    intro i
    rw [abs_read_moveTape]
    exact h.marked i
  refine ⟨hp, hmark, fun i => ?_⟩
  change read (c.Tape.move d) (sourcePos A.1 (shifted A.2 p)) i = _
  rw [hpos, abs_read_moveTape]
  cases d
  · rw [shift, read_move_left]
    exact h.contents i
  · rw [shift, read_move_right]
    exact h.contents i

/-- All simulation transitions are executable using only one physical TM0 instruction. -/
def action (M : TM0.Machine Γ Λ) (sim : Bool → Λ → Q) (after : Q)
    (neg : Bool) (q : Λ) (a : Symbol Γ) : Option (Q × TM0.Stmt (Symbol Γ)) :=
  match M q (track neg a) with
  | none => some (after, .write a)
  | some (q', .write v) => some (sim neg q', .write (put neg v a))
  | some (q', .move d) =>
    let A := foldMove neg d a.1
    some (sim A.1 q', motionStmt A.2 a)

theorem terminal_iff {M : TM0.Machine Γ Λ} {c : TM0.Cfg Γ Λ} :
    TM0.step M c = none ↔ M c.q c.Tape.head = none := by
  cases c with
  | mk q T => exact Option.map_eq_none_iff

theorem forward_step (M : TM0.Machine Γ Λ) (N : TM0.Machine (Symbol Γ) Q)
    (sim : Bool → Λ → Q) (after : Q)
    (hN : ∀ neg q a, N (sim neg q) a = action M sim after neg q a)
    {c d : TM0.Cfg Γ Λ} {neg : Bool} {p : ℤ} {T : Tape (Symbol Γ)}
    (hR : Represents c neg p T) (hs : TM0.step M c = some d) :
    ∃ neg' p' T', Represents d neg' p' T' ∧
      SafeStep N (⟨sim neg c.q, T⟩, p) (⟨sim neg' d.q, T'⟩, p') := by
  rcases c with ⟨q, U⟩
  have hhead : U.head = track neg T.head := hR.head
  change Option.map _ (M q U.head) = some d at hs
  cases hM : M q U.head with
  | none => simp only [hM, Option.map_none, reduceCtorEq] at hs
  | some x =>
    obtain ⟨q', a⟩ := x
    cases a with
    | write v =>
      simp only [hM, Option.map_some, Option.some.injEq] at hs
      subst d
      refine ⟨neg, p, T.write (put neg v T.head), hR.write q' v, ?_, hR.safe, hR.safe⟩
      simp only [MarkedReturn.step, TM0.step, nextPosition, hN, action, ← hhead, hM,
        Option.map_some]
    | move d' =>
      simp only [hM, Option.map_some, Option.some.injEq] at hs
      subst d
      let A := foldMove neg d' T.head.1
      have hr := hR.move q' d'
      refine ⟨A.1, shifted A.2 p, moveTape A.2 T, hr, ?_, hR.safe, hr.safe⟩
      have he : foldMove neg d' T.head.1 = A := rfl
      rcases ha : A.2 with (_ | dir)
      · simp only [MarkedReturn.step, TM0.step, nextPosition, hN, action, ← hhead, hM, he, ha,
          motionStmt, shifted, moveTape, Option.map_none, Option.getD_none, Tape.write_self,
          Option.map_some]
      · cases dir <;>
          simp only [MarkedReturn.step, TM0.step, nextPosition, hN, action, ← hhead, hM, he, ha,
            motionStmt, shifted, shift, moveTape, Option.map_some, Option.getD_some]

theorem source_terminal_step (M : TM0.Machine Γ Λ) (N : TM0.Machine (Symbol Γ) Q)
    (sim : Bool → Λ → Q) (after : Q)
    (hN : ∀ neg q a, N (sim neg q) a = action M sim after neg q a)
    {c : TM0.Cfg Γ Λ} {neg : Bool} {p : ℤ} {T : Tape (Symbol Γ)}
    (hR : Represents c neg p T) (hs : TM0.step M c = none) :
    SafeStep N (⟨sim neg c.q, T⟩, p) (⟨after, T⟩, p) := by
  refine ⟨?_, hR.safe, hR.safe⟩
  have hM := terminal_iff.mp hs
  simp only [MarkedReturn.step, TM0.step, nextPosition, hN, action, ← hR.head, hM,
    Option.map_some, Tape.write_self]

end Simulation

end HaltingLCS.FoldMachine

#print axioms HaltingLCS.FoldMachine.foldMove_spec
#print axioms HaltingLCS.FoldMachine.Represents.write
#print axioms HaltingLCS.FoldMachine.Represents.move
#print axioms HaltingLCS.FoldMachine.forward_step
#print axioms HaltingLCS.FoldMachine.source_terminal_step
