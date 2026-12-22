import FoldMachine

/-! The actual finite-state input-writing prefix. Source symbols are written on
the positive track starting at physical cell zero. The other track and the
boundary marker are preserved. The prefix rewinds before simulation begins. -/

namespace HaltingLCS.HardwiredInput

open Turing HaltingLCS.MarkedReturn HaltingLCS.FoldMachine
open Papers.LowTotalDegree.BCSHalting.TableauTM0

/-- Two input-writer phases per cursor, two tracks per source state, and
three fixed controller states (rewind, return, accept). -/
abbrev Control (n : ℕ) (Λ : Type*) :=
  (Fin (n + 1) × Bool) ⊕ ((Bool × Λ) ⊕ Fin 3)

def writeInput {n : ℕ} {Λ : Type*} (i : Fin (n + 1)) : Control n Λ := .inl (i, false)
instance {n : ℕ} {Λ : Type*} : Inhabited (Control n Λ) := ⟨writeInput 0⟩

def moveInput {n : ℕ} {Λ : Type*} (i : Fin (n + 1)) : Control n Λ := .inl (i, true)
def simulate {n : ℕ} {Λ : Type*} (neg : Bool) (q : Λ) : Control n Λ := .inr (.inl (neg, q))
def rewind {n : ℕ} {Λ : Type*} : Control n Λ := .inr (.inr 0)
def returning {n : ℕ} {Λ : Type*} : Control n Λ := .inr (.inr 1)
def accept {n : ℕ} {Λ : Type*} : Control n Λ := .inr (.inr 2)

theorem control_count (n : ℕ) (Λ : Type*) [Fintype Λ] :
    Fintype.card (Control n Λ) = 2 * (n + 1) + 2 * Fintype.card Λ + 3 := by
  simp only [Control, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

theorem alphabet_count (Γ : Type*) [Fintype Γ] :
    Fintype.card (Symbol Γ) = 2 * Fintype.card Γ ^ 2 := by
  simp only [Symbol, Fintype.card_prod, Fintype.card_bool, pow_two]

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Direct normalization of an explicitly given source transition table and
input; no runtime-dependent state or table entry is generated. -/
def normalize (M : TM0.Machine Γ Λ) (input : List Γ) :
    TM0.Machine (Symbol Γ) (Control input.length Λ)
  | .inl (i, moving), a =>
    if hi : i.val < input.length then
      if moving then
        some (writeInput ⟨i.val + 1, by omega⟩, .move .right)
      else
        some (moveInput i, .write (put false (input.getD i.val default) a))
    else
      some (rewind, .write a)
  | .inr (.inl (neg, q)), a => action M simulate returning neg q a
  | .inr (.inr phase), a =>
    if phase = 0 then sweep rewind (simulate false default) a
    else if phase = 1 then sweep returning accept a
    else none

theorem simulation_rule (M : TM0.Machine Γ Λ) (input : List Γ)
    (neg : Bool) (q : Λ) (a : Symbol Γ) :
    normalize M input (simulate neg q) a = action M simulate returning neg q a := rfl

theorem rewind_rule (M : TM0.Machine Γ Λ) (input : List Γ) (a : Symbol Γ) :
    normalize M input rewind a = sweep rewind (simulate false default) a := rfl

theorem return_rule (M : TM0.Machine Γ Λ) (input : List Γ) (a : Symbol Γ) :
    normalize M input returning a = sweep returning accept a := rfl

theorem accept_rule (M : TM0.Machine Γ Λ) (input : List Γ) (a : Symbol Γ) :
    normalize M input accept a = none := rfl

theorem write_rule (M : TM0.Machine Γ Λ) (input : List Γ)
    (i : Fin (input.length + 1)) (hi : i.val < input.length) (a : Symbol Γ) :
    normalize M input (writeInput i) a =
      some (moveInput i, .write (put false (input.getD i.val default) a)) := by
  simp [normalize, writeInput, hi]

theorem move_rule (M : TM0.Machine Γ Λ) (input : List Γ)
    (i : Fin (input.length + 1)) (hi : i.val < input.length) (a : Symbol Γ) :
    normalize M input (moveInput i) a =
      some (writeInput ⟨i.val + 1, by omega⟩, .move .right) := by
  simp [normalize, moveInput, hi]

theorem prefix_end_rule (M : TM0.Machine Γ Λ) (input : List Γ) (a : Symbol Γ) :
    normalize M input (writeInput (Fin.last input.length)) a = some (rewind, .write a) := by
  simp [normalize, writeInput]

/-- The positive track contains exactly the already-written input prefix;
the negative track is blank at all nonnegative physical coordinates. -/
structure Filled (input : List Γ) (k : ℕ) (T : Tape (Symbol Γ)) (p : ℤ) : Prop where
  marked : MarkerAt T p
  positive : ∀ i : ℕ, track false (MarkedReturn.read T p i) =
    if i < k then input.getD i default else default
  negative : ∀ i : ℕ, track true (MarkedReturn.read T p i) = default

theorem initial_filled (input : List Γ) :
    Filled input 0 (Tape.mk₁ [leftMark]) 0 := by
  have hs (i : ℕ) : MarkedReturn.read (Tape.mk₁ [leftMark (Γ := Γ)]) 0 i =
      ([leftMark (Γ := Γ)] : List (Symbol Γ)).getD i default := by
    rw [MarkedReturn.read, sub_zero]
    exact init_symbol_nonnegative (Λ := Unit) [leftMark (Γ := Γ)] i
  refine ⟨marked_init, ?_, ?_⟩
  · intro i
    rw [hs, ite_eq_right (Nat.not_lt_zero i)]
    cases i <;> rfl
  · intro i
    rw [hs]
    cases i <;> rfl

theorem Filled.write_move {input : List Γ} {k : ℕ} {T : Tape (Symbol Γ)}
    (h : Filled input k T k) :
    Filled input (k + 1) ((T.write (put false (input.getD k default) T.head)).move .right)
      ((k + 1 : ℕ) : ℤ) := by
  rw [Nat.cast_add, Nat.cast_one]
  refine ⟨(h.marked.write (put false (input.getD k default) T.head) rfl).move_right, ?_, ?_⟩
  · intro i
    rw [read_move_right, read_write]
    by_cases hi : i = k
    · subst i
      rw [ite_eq_left rfl, track_put, ite_eq_left (by omega)]
    · have hi' : (i : ℤ) ≠ (k : ℤ) := by exact_mod_cast hi
      have hk : i < k + 1 ↔ i < k := by omega
      rw [ite_eq_right hi', h.positive]
      simp only [hk]
  · intro i
    rw [read_move_right, read_write]
    by_cases hi : i = k
    · subst i
      rw [ite_eq_left rfl, track_put_other (by decide), ← read_head T (k : ℤ), h.negative]
    · have hi' : (i : ℤ) ≠ (k : ℤ) := by exact_mod_cast hi
      rw [ite_eq_right hi', h.negative]

theorem writer_reaches (M : TM0.Machine Γ Λ) (input : List Γ) (k : ℕ) (hk : k ≤ input.length) :
    ∃ T : Tape (Symbol Γ), Filled input k T k ∧
      SafeReach (normalize M input) (TM0.init [leftMark], 0)
        (⟨writeInput ⟨k, by omega⟩, T⟩, (k : ℤ)) := by
  induction k with
  | zero => exact ⟨_, initial_filled input, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    obtain ⟨T, hT, hreach⟩ := ih (by omega)
    let i : Fin (input.length + 1) := ⟨k, by omega⟩
    have hi : i.val < input.length := hk
    let U := T.write (put false (input.getD k default) T.head)
    let V := U.move .right
    have hw : SafeStep (normalize M input) (⟨writeInput i, T⟩, (k : ℤ))
        (⟨moveInput i, U⟩, (k : ℤ)) := by
      refine ⟨?_, by omega, by omega⟩
      simp only [MarkedReturn.step, TM0.step, nextPosition, write_rule M input i hi, Option.map_some]
      rfl
    have hm : SafeStep (normalize M input) (⟨moveInput i, U⟩, (k : ℤ))
        (⟨writeInput ⟨k + 1, by omega⟩, V⟩, ((k + 1 : ℕ) : ℤ)) := by
      refine ⟨?_, by omega, by omega⟩
      simp only [MarkedReturn.step, TM0.step, nextPosition, move_rule M input i hi, Option.map_some,
        Nat.cast_add, Nat.cast_one]
      rfl
    exact ⟨V, hT.write_move, (hreach.tail hw).tail hm⟩

theorem prepared_input (M : TM0.Machine Γ Λ) (input : List Γ) :
    ∃ T : Tape (Symbol Γ), Filled input input.length T 0 ∧
      SafeReach (normalize M input) (TM0.init [leftMark], 0)
        (⟨simulate false (default : Λ), T⟩, 0) := by
  obtain ⟨T, hT, hreach⟩ := writer_reaches M input input.length le_rfl
  have hrew : SafeStep (normalize M input) (⟨writeInput (Fin.last input.length), T⟩,
      (input.length : ℤ)) (⟨rewind, T⟩, (input.length : ℤ)) := by
    refine ⟨?_, by omega, by omega⟩
    simp only [MarkedReturn.step, TM0.step, nextPosition, prefix_end_rule, Option.map_some,
      Tape.write_self]
  obtain ⟨U, hrun, hread⟩ := sweep_to_marker (normalize M input) rewind
    (simulate false (default : Λ)) (rewind_rule M input) input.length T hT.marked
  refine ⟨U, ⟨?_, ?_, ?_⟩, (hreach.tail hrew).trans hrun⟩
  · intro i
    rw [hread]
    exact hT.marked i
  · intro i
    rw [hread]
    exact hT.positive i
  · intro i
    rw [hread]
    exact hT.negative i

end HaltingLCS.HardwiredInput

#print axioms HaltingLCS.HardwiredInput.control_count
#print axioms HaltingLCS.HardwiredInput.alphabet_count
#print axioms HaltingLCS.HardwiredInput.writer_reaches
#print axioms HaltingLCS.HardwiredInput.prepared_input
