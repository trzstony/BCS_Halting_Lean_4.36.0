module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TableauRowScans

/-- A two-state scan with a rejecting transition on a second head. -/
def headStep (seen head : Bool) : Option Bool :=
  if head then if seen then none else some true else some seen

def scanHeads : Bool → List Bool → Option Bool
  | seen, [] => some seen
  | seen, b :: bs => (headStep seen b).bind fun seen' => scanHeads seen' bs

theorem scanHeads_iff (seen : Bool) (row : List Bool) :
    scanHeads seen row = some true ↔
      row.count true + (if seen then 1 else 0) = 1 := by
  induction row generalizing seen with
  | nil => cases seen <;> decide
  | cons a as ih =>
    cases a <;> cases seen <;> simp [scanHeads, headStep, ih]

/-- Requiring the final state to be true rejects both zero and two heads. -/
theorem scanHeads_exactly_one (row : List Bool) :
    scanHeads false row = some true ↔ row.count true = 1 := by
  simpa using scanHeads_iff false row

/-- The unconsumed suffix of the input is the scan state. Once empty, the
scanner stays there only on blanks. -/
def inputStep {A : Type} [DecidableEq A] (blank : A) : List A → A → Option (List A)
  | [], a => if a = blank then some [] else none
  | i :: is, a => if a = i then some is else none

def scanInput {A : Type} [DecidableEq A] (blank : A) : List A → List A → Option (List A)
  | is, [] => some is
  | is, a :: as => (inputStep blank is a).bind fun is' => scanInput blank is' as

/-- No prefix of a longer input can pass the required completed-state check. -/
theorem scanInput_accept_iff {A : Type} [DecidableEq A] (blank : A) (input row : List A) :
    scanInput blank input row = some [] ↔ ∃ n, row = input ++ List.replicate n blank := by
  induction row generalizing input with
  | nil =>
    cases input with
    | nil => exact ⟨fun _ => ⟨0,rfl⟩, fun _ => rfl⟩
    | cons i is => simp [scanInput]
  | cons a as ih =>
    cases input with
    | nil =>
      simp only [scanInput, inputStep, List.nil_append]
      constructor
      · intro h
        split at h
        next ha =>
          have h' : scanInput blank [] as = some [] := h
          obtain ⟨n, hn⟩ := (ih []).1 h'
          exact ⟨n+1, by simp [ha, hn, List.replicate_succ]⟩
        next => contradiction
      · rintro ⟨n, hn⟩
        cases n with
        | zero => simp at hn
        | succ n =>
          simp only [List.replicate_succ, List.cons.injEq] at hn
          rw [ite_eq_left hn.1]
          exact (ih []).2 ⟨n, hn.2⟩
    | cons i is =>
      simp only [scanInput, inputStep, List.cons_append, List.cons.injEq]
      by_cases h : a = i
      · subst i
        simp only [ite_true, Option.bind_some, true_and]
        exact ih is
      · simp [h]

theorem scanInput_no_truncation {A : Type} [DecidableEq A] {blank : A} {input row : List A}
    (hshort : row.length < input.length) : scanInput blank input row ≠ some [] := by
  intro h
  obtain ⟨n, hn⟩ := (scanInput_accept_iff blank input row).1 h
  rw [hn, List.length_append, List.length_replicate] at hshort
  omega

/-- The local trace checker stores one state per boundary between cells.
Adjacent cells agree on the state at their common boundary. -/
inductive LocalTrace {Q A : Type} (step : Q → A → Option Q) : Q → List A → Q → Prop
  | nil (q : Q) : LocalTrace step q [] q
  | cons {q q' r : Q} {a : A} {as : List A} :
      step q a = some q' → LocalTrace step q' as r → LocalTrace step q (a :: as) r

def run {Q A : Type} (step : Q → A → Option Q) : Q → List A → Option Q
  | q, [] => some q
  | q, a :: as => (step q a).bind fun q' => run step q' as

theorem localTrace_iff_run {Q A : Type} (step : Q → A → Option Q)
    (q r : Q) (row : List A) : LocalTrace step q row r ↔ run step q row = some r := by
  constructor
  · intro h
    induction h with
    | nil _ => rfl
    | cons hs _ ih => simp [run, hs, ih]
  · induction row generalizing q with
    | nil =>
      intro h
      have he : q = r := Option.some.inj h
      exact he ▸ LocalTrace.nil q
    | cons a as ih =>
      cases h : step q a with
      | none => simp [run, h]
      | some q' =>
        intro hr
        exact LocalTrace.cons h (ih q' (by simpa [run, h] using hr))

theorem local_head_scan_iff (seen : Bool) (row : List Bool) :
    LocalTrace headStep seen row true ↔ row.count true + (if seen then 1 else 0) = 1 := by
  have go (q : Bool) (as : List Bool) : run headStep q as = scanHeads q as := by
    induction as generalizing q with
    | nil => rfl
    | cons a as ih => simp only [run, scanHeads, ih]
  rw [localTrace_iff_run, go, scanHeads_iff]

theorem local_input_scan_iff {A : Type} [DecidableEq A] (blank : A) (input row : List A) :
    LocalTrace (inputStep blank) input row [] ↔ ∃ n, row = input ++ List.replicate n blank := by
  have go (q as : List A) : run (inputStep blank) q as = scanInput blank q as := by
    induction as generalizing q with
    | nil => rfl
    | cons a as ih => simp only [run, scanInput, ih]
  rw [localTrace_iff_run, go, scanInput_accept_iff]

/-- The usable finite-state input checker. The phase is the number of input
symbols already consumed. No state can skip remaining input or run past it. -/
def cursorStep {A : Type} [DecidableEq A] (blank : A) (input : List A)
    (q : Fin (input.length + 1)) (a : A) : Option (Fin (input.length + 1)) :=
  if h : q.val < input.length then
    if a = input[q.val] then some ⟨q.val + 1, by omega⟩ else none
  else if a = blank then some q else none

theorem cursorStep_drop {A : Type} [DecidableEq A] (blank : A) (input : List A)
    (q : Fin (input.length + 1)) (a : A) :
    (cursorStep blank input q a).map (fun r => input.drop r.val) =
      inputStep blank (input.drop q.val) a := by
  unfold cursorStep
  split <;> rename_i h
  · rw [List.drop_eq_getElem_cons h]
    by_cases he : a = input[q.val] <;> simp [inputStep, he]
  · rw [List.drop_of_length_le (by omega : input.length ≤ q.val)]
    by_cases he : a = blank
    · simp only [he, ite_true, Option.map_some, inputStep]
      exact congrArg some (List.drop_of_length_le (by omega))
    · simp [inputStep, he]

theorem run_cursor_map {A : Type} [DecidableEq A] (blank : A) (input row : List A)
    (q : Fin (input.length + 1)) :
    (run (cursorStep blank input) q row).map (fun r => input.drop r.val) =
      run (inputStep blank) (input.drop q.val) row := by
  induction row generalizing q with
  | nil => rfl
  | cons a as ih =>
    have h := cursorStep_drop blank input q a
    unfold run
    cases hs : cursorStep blank input q a with
    | none =>
      rw [hs] at h
      rw [← h]
      rfl
    | some q' =>
      rw [hs] at h
      rw [← h]
      exact ih q'

theorem completed_cursor_iff {A : Type} [DecidableEq A] (blank : A) (input row : List A) :
    LocalTrace (cursorStep blank input) 0 row (Fin.last input.length) ↔
      ∃ n, row = input ++ List.replicate n blank := by
  rw [← local_input_scan_iff, localTrace_iff_run, localTrace_iff_run]
  have h := run_cursor_map blank input row 0
  rw [Fin.val_zero, List.drop_zero] at h
  rw [← h]
  cases hr : run (cursorStep blank input) 0 row with
  | none => simp
  | some q =>
    simp only [Option.map_some, Option.some.injEq, List.drop_eq_nil_iff]
    constructor
    · rintro rfl
      exact le_rfl
    · intro hq
      exact Fin.ext (by have := q.isLt; simp only [Fin.val_last]; omega)

end Papers.LowTotalDegree.BCSHalting.TableauRowScans
