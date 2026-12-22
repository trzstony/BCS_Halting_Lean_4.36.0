module

public import Papers.LowTotalDegree.BCSHalting.TableauRowScans
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TableauBottomScan

open TableauRowScans
set_option linter.style.whitespace false

variable {A Q : Type} [DecidableEq A] [DecidableEq Q]

/-- No cursor means that the initial head has not yet been seen.
After the head there can be no further head, and the input cursor never resets. -/
def step (blank : A) (start : Q) (input : List A)
    (phase : Option (Fin (input.length + 1))) (cell : A × Option Q) :
    Option (Option (Fin (input.length + 1))) :=
  match phase, cell.2 with
  | none, none => if cell.1 = blank then some none else none
  | none, some q => if q = start then (cursorStep blank input 0 cell.1).map some else none
  | some p, none => (cursorStep blank input p cell.1).map some
  | some _, some _ => none

theorem afterHead_iff (blank : A) (start : Q) (input : List A)
    (p r : Fin (input.length + 1)) (row : List (A × Option Q)) :
    LocalTrace (step blank start input) (some p) row (some r) ↔
      (∀ c ∈ row, c.2 = none) ∧
        LocalTrace (cursorStep blank input) p (row.map Prod.fst) r := by
  simp only [localTrace_iff_run]
  induction row generalizing p with
  | nil => simp [run]
  | cons c cs ih =>
    rcases c with ⟨a, q⟩
    cases q with
    | none =>
      cases hp : cursorStep blank input p a <;> simp [run, step, hp, ih]
    | some q => simp [run, step]

/-- The accepted row consists of blank headless cells, the unique initial
head, and a headless suffix. The input begins at the head (not at the wall). -/
theorem accept_iff (blank : A) (start : Q) (input : List A) (row : List (A × Option Q)) :
    LocalTrace (step blank start input) none row (some (Fin.last input.length)) ↔
      ∃ n a tail, row = List.replicate n (blank, none) ++ (a, some start) :: tail ∧
        (∀ c ∈ tail, c.2 = none) ∧
        ∃ m, a :: tail.map Prod.fst = input ++ List.replicate m blank := by
  induction row with
  | nil => simp [localTrace_iff_run, run]
  | cons c cs ih =>
    rcases c with ⟨a,q⟩
    cases q with
    | none =>
      constructor
      · intro h
        rw [localTrace_iff_run, run] at h
        have ha : a = blank := by
          by_contra hn
          simp [step, hn] at h
        subst a
        have h' : LocalTrace (step blank start input) none cs
            (some (Fin.last input.length)) := by
          rw [localTrace_iff_run]
          simpa [step] using h
        obtain ⟨n, b, tail, hrow, ht, hi⟩ := ih.mp h'
        exact ⟨n+1,b,tail,by simp [List.replicate_succ, hrow],ht,hi⟩
      · rintro ⟨n,b,tail,hr,ht,hi⟩
        cases n with
        | zero => simp at hr
        | succ n =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq,
            Prod.mk.injEq] at hr
          have hh := ih.mpr ⟨n,b,tail,hr.2,ht,hi⟩
          rw [localTrace_iff_run, run]
          simpa [step, hr.1.1] using (localTrace_iff_run ..).mp hh
    | some q =>
      constructor
      · intro h
        rw [localTrace_iff_run, run] at h
        have hq : q = start := by
          by_contra hn
          simp [step, hn] at h
        subst q
        cases hp : cursorStep blank input 0 a with
        | none => simp [step, hp] at h
        | some p =>
          have h' : LocalTrace (step blank start input) (some p) cs
              (some (Fin.last input.length)) := by
            rw [localTrace_iff_run]
            simpa [step, hp] using h
          have hh := (afterHead_iff blank start input p _ cs).mp h'
          exact ⟨0,a,cs,rfl,hh.1,
            (completed_cursor_iff blank input _).mp (.cons hp hh.2)⟩
      · rintro ⟨n,b,tail,hr,ht,hi⟩
        cases n with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, List.cons.injEq,
            Prod.mk.injEq, Option.some.injEq] at hr
          obtain ⟨⟨ha,hq⟩,htail⟩ := hr
          subst b
          subst q
          subst tail
          have h := (completed_cursor_iff blank input _).mpr hi
          cases h with
          | cons hp hh =>
            have h' := (afterHead_iff blank start input _ _ cs).mpr ⟨ht,hh⟩
            rw [localTrace_iff_run, run]
            simpa [step, hp] using (localTrace_iff_run ..).mp h'
        | succ n => simp [List.replicate_succ] at hr

/-- Edge annotations along a finite interval imply the finite-state trace. -/
theorem trace_of_edges {S B : Type} (advance : S → B → Option S) (n : ℕ)
    (cells : ℕ → B) (phases : ℕ → S)
    (h : ∀ i < n, advance (phases i) (cells i) = some (phases (i+1))) :
    LocalTrace advance (phases 0) (List.ofFn (fun i : Fin n => cells i.val)) (phases n) := by
  induction n generalizing cells phases with
  | zero => simpa using LocalTrace.nil (step := advance) (phases 0)
  | succ n ih =>
    rw [List.ofFn_succ]
    exact LocalTrace.cons (h 0 (by omega))
      (ih (fun i => cells (i+1)) (fun i => phases (i+1))
        (fun i hi => h (i+1) (by omega)))

/-- Any accepted trace can be written as adjacent edge annotations. -/
theorem edges_of_trace {S B : Type} (advance : S → B → Option S) (n : ℕ)
    (cells : ℕ → B) (first last : S)
    (h : LocalTrace advance first (List.ofFn (fun i : Fin n => cells i.val)) last) :
    ∃ phases : ℕ → S, phases 0 = first ∧ phases n = last ∧
      ∀ i < n, advance (phases i) (cells i) = some (phases (i+1)) := by
  induction n generalizing cells first with
  | zero =>
    have he : first = last := by simpa [localTrace_iff_run, run] using h
    exact ⟨fun _ => first, rfl, he, fun i hi => by omega⟩
  | succ n ih =>
    rw [List.ofFn_succ] at h
    cases h with
    | cons hs ht =>
      obtain ⟨p, hp, hlast, hedges⟩ := ih (fun i => cells (i+1)) _ ht
      refine ⟨fun | 0 => first | i+1 => p i, rfl, hlast, ?_⟩
      intro i hi
      cases i with
      | zero => simpa only [hp, Fin.val_zero] using hs
      | succ i => exact hedges i (by omega)

theorem getElem_of_list_eq {B : Type} {l r : List B} (h : l = r)
    (i : ℕ) (hl : i < l.length) (hr : i < r.length) : l[i] = r[i] := by
  cases h
  rfl

omit [DecidableEq A] [DecidableEq Q] in
theorem row_get (blank : A) (start : Q) (input : List A) (k : ℕ) (a : A)
    (tail : List (A × Option Q)) (m i : ℕ)
    (ht : ∀ c ∈ tail, c.2 = none)
    (hs : a :: tail.map Prod.fst = input ++ List.replicate m blank)
    (hi : i < (List.replicate k (blank, none) ++ (a, some start) :: tail).length) :
    (List.replicate k (blank, none) ++ (a, some start) :: tail)[i] =
      (if i < k then blank else input.getD (i-k) blank,
        if i = k then some start else none) := by
  simp only [List.length_append, List.length_replicate, List.length_cons] at hi
  by_cases hik : i < k
  · rw [List.getElem_append_left (by simpa using hik)]
    simp [hik, show i ≠ k by omega]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate, hik, ite_false]
    have hx : i-k < (a :: tail.map Prod.fst).length := by
      simp only [List.length_cons, List.length_map]
      omega
    have hs' : (a :: tail.map Prod.fst)[i-k] = input.getD (i-k) blank := by
      have hh : i-k < (input ++ List.replicate m blank).length := by simpa only [← hs] using hx
      have heq : (a :: tail.map Prod.fst)[i-k] = (input ++ List.replicate m blank)[i-k] :=
        getElem_of_list_eq hs (i-k) hx hh
      rw [heq, List.getD_eq_getElem?_getD]
      by_cases hb : i-k < input.length
      · rw [List.getElem_append_left hb, List.getElem?_eq_getElem hb]
        rfl
      · rw [List.getElem_append_right (by omega), List.getElem_replicate,
          List.getElem?_eq_none (by omega)]
        rfl
    by_cases heq : i = k
    · subst i
      simpa using hs'
    · obtain ⟨j,hj⟩ : ∃ j, i-k = j+1 := ⟨i-k-1, by omega⟩
      simp only [hj, List.getElem_cons_succ, List.getElem_map, heq, ite_false] at hs' ⊢
      exact Prod.ext hs' (ht _ (List.getElem_mem _))


/-- Read the unique initial head column and the exact input symbol at every
active coordinate of an accepted bottom row. -/
theorem decode_row (blank : A) (start : Q) (input : List A) (width : ℕ)
    (cells : ℕ → A × Option Q)
    (h : LocalTrace (step blank start input) none
      (List.ofFn (fun i : Fin width => cells i.val)) (some (Fin.last input.length))) :
    ∃ k < width, k + input.length ≤ width ∧ ∀ i < width,
      cells i = (if i < k then blank else input.getD (i-k) blank,
        if i = k then some start else none) := by
  obtain ⟨k,a,tail,hr,ht,m,hs⟩ := (accept_iff blank start input _).mp h
  have hw := congrArg List.length hr
  have hm := congrArg List.length hs
  simp only [List.length_ofFn, List.length_append, List.length_replicate,
    List.length_cons, List.length_map] at hw hm
  refine ⟨k,by omega,by omega,?_⟩
  intro i hi
  have he : cells i =
      (List.replicate k (blank, none) ++ (a, some start) :: tail)[i]'(by
        simpa only [← hr, List.length_ofFn] using hi) := by
    rw [← List.getElem_ofFn (f := fun j : Fin width => cells j.val) (h := by simpa using hi)]
    exact getElem_of_list_eq hr i _ _
  exact he.trans (row_get blank start input k a tail m i ht hs _)

/-- A finite interval containing the initial head and entire input admits an
accepting initialization trace; no extra room is needed when input is empty. -/
theorem encode_row (blank : A) (start : Q) (input : List A) (width k : ℕ)
    (hk : k < width) (hi : k + input.length ≤ width)
    (cells : ℕ → A × Option Q)
    (hc : ∀ i < width, cells i = (if i < k then blank else input.getD (i-k) blank,
      if i = k then some start else none)) :
    LocalTrace (step blank start input) none
      (List.ofFn (fun i : Fin width => cells i.val)) (some (Fin.last input.length)) := by
  let m := width-k-input.length
  have hl : (input ++ List.replicate m blank).length = width-k := by simp [m]; omega
  cases e : input ++ List.replicate m blank with
  | nil => simp [e] at hl; omega
  | cons a rest =>
    let tail : List (A × Option Q) := rest.map (fun b => (b, none))
    have ht : ∀ c ∈ tail, c.2 = none := by
      intro c h
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      rfl
    have hs : a :: tail.map Prod.fst = input ++ List.replicate m blank := by
      simp [tail, List.map_map, Function.comp_def, e]
    have hr : (List.ofFn (fun i : Fin width => cells i.val)) =
        List.replicate k (blank, none) ++ (a, some start) :: tail := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_append, List.length_replicate,
          List.length_cons, tail, List.length_map]
        simp only [e, List.length_cons] at hl
        omega
      · intro i hleft hright
        have hi' : i < width := by simpa only [List.length_ofFn] using hleft
        rw [List.getElem_ofFn, hc i hi']
        exact (row_get blank start input k a tail m i ht hs hright).symm
    exact (accept_iff blank start input _).mpr ⟨k,a,tail,hr,ht,m,hs⟩

end Papers.LowTotalDegree.BCSHalting.TableauBottomScan
