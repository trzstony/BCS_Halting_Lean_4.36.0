module

public import Papers.LowTotalDegree.BCSHalting.TableauTM0
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TableauTM0

open Turing
open Turing.TM0
set_option linter.style.whitespace false

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def history (M : Machine Γ Λ) (input : List Γ) (t : ℕ) : Cfg Γ Λ :=
  (latchedStep M)^[t] (TM0.init input)

def headHistory (M : Machine Γ Λ) (input : List Γ) (origin : ℤ) : ℕ → ℤ
  | 0 => origin
  | t+1 => nextPosition M (history M input t) (headHistory M input origin t)

theorem history_succ (M : Machine Γ Λ) (input : List Γ) (t : ℕ) :
    history M input (t+1) = latchedStep M (history M input t) :=
  Function.iterate_succ_apply' _ _ _

/-- What the local checks inside a seam-bounded rectangle enforce.
The bottom-row condition is separated here from its finite cursor encoding. -/
structure LegalRectangle (M : Machine Γ Λ) (input : List Γ) (origin lo hi : ℤ) (height : ℕ)
    (rows : ℕ → ℤ → Cell Γ Λ) : Prop where
  origin_mem : lo ≤ origin ∧ origin ≤ hi
  bottom : ∀ i, lo ≤ i → i ≤ hi → rows 0 i = encodeCell (TM0.init input) origin i
  guard : ∀ t, t < height → ∀ i, lo ≤ i → i ≤ hi →
    noExit M (decide (i = lo)) (decide (i = hi)) (rows t i) = true
  step : ∀ t, t < height → ∀ i, lo ≤ i → i ≤ hi → rows (t+1) i =
    nextCell M (sentinel (rows t (i-1)) (decide (i = lo))) (rows t i)
      (sentinel (rows t (i+1)) (decide (i = hi)))
  top : ∀ i, lo ≤ i → i ≤ hi → acceptingCell M (rows height i) = true

theorem LegalRectangle.decode {M : Machine Γ Λ} {input : List Γ}
    {origin lo hi : ℤ} {height : ℕ} {rows : ℕ → ℤ → Cell Γ Λ}
    (R : LegalRectangle M input origin lo hi height rows) (t : ℕ) (ht : t ≤ height) :
    let h := headHistory M input origin t
    (lo ≤ h ∧ h ≤ hi) ∧ ∀ i, lo ≤ i → i ≤ hi → rows t i = encodeCell (history M input t) h i := by
  induction t with
  | zero => exact ⟨R.origin_mem, R.bottom⟩
  | succ t ih =>
    obtain ⟨hpos, hrow⟩ := ih (by omega)
    let h := headHistory M input origin t
    have hlt : t < height := by omega
    have hg := R.guard t hlt h hpos.1 hpos.2
    rw [hrow h hpos.1 hpos.2] at hg
    refine ⟨nextPosition_mem M (history M input t) lo hi h hpos hg, ?_⟩
    intro i hlo hhi
    have left_eq :
        sentinel (rows t (i-1)) (decide (i = lo)) =
          sentinel (encodeCell (history M input t) h (i-1)) (decide (i = lo)) := by
      by_cases he : i = lo
      · simp [sentinel, he]
      · rw [hrow _ (by omega) (by omega)]
    have right_eq :
        sentinel (rows t (i+1)) (decide (i = hi)) =
          sentinel (encodeCell (history M input t) h (i+1)) (decide (i = hi)) := by
      by_cases he : i = hi
      · simp [sentinel, he]
      · rw [hrow _ (by omega) (by omega)]
    rw [R.step t hlt i hlo hhi, left_eq, right_eq, hrow i hlo hhi,
      nextCell_bounded M _ lo hi h i hpos, history_succ]
    rfl

theorem LegalRectangle.halts {M : Machine Γ Λ} {input : List Γ}
    {origin lo hi : ℤ} {height : ℕ} {rows : ℕ → ℤ → Cell Γ Λ}
    (R : LegalRectangle M input origin lo hi height rows) : (TM0.eval M input).Dom := by
  obtain ⟨hpos, hrow⟩ := R.decode height le_rfl
  let h := headHistory M input origin height
  have htop := R.top h hpos.1 hpos.2
  rw [hrow h hpos.1 hpos.2, accepting_at_head] at htop
  exact (terminal_iterate_iff_dom M input).1 ⟨height, htop⟩

theorem noExit_of_next_mem (M : Machine Γ Λ) (c : Cfg Γ Λ) (lo hi h : ℤ)
    (hn : lo ≤ nextPosition M c h ∧ nextPosition M c h ≤ hi) :
    noExit M (decide (h = lo)) (decide (h = hi)) (encodeCell c h h) = true := by
  rw [encodeCell_head]
  cases ht : M c.q c.Tape.head with
  | none => simp [noExit, ht]
  | some p =>
    obtain ⟨q,a⟩ := p
    cases a with
    | write b => simp [noExit, ht]
    | move d =>
      cases d <;> simp [nextPosition, ht] at hn <;> simp [noExit, ht] <;> omega

theorem realized_rectangle (M : Machine Γ Λ) (input : List Γ) (origin lo hi : ℤ) (height : ℕ)
    (hmem : ∀ t, t ≤ height →
      lo ≤ headHistory M input origin t ∧ headHistory M input origin t ≤ hi)
    (hhalt : TM0.step M (history M input height) = none) :
    LegalRectangle M input origin lo hi height
      (fun t i => encodeCell (history M input t) (headHistory M input origin t) i) := by
  refine ⟨hmem 0 (Nat.zero_le _), ?_, ?_, ?_, ?_⟩
  · intros
    rfl
  · intro t ht i _ _
    let h := headHistory M input origin t
    by_cases he : i = h
    · subst i
      exact noExit_of_next_mem M _ lo hi _ (hmem (t+1) (by omega))
    · simp [noExit, encodeCell_snd_ne _ _ _ (show i ≠ headHistory M input origin t from he)]
  · intro t ht i _ _
    rw [nextCell_bounded M _ lo hi _ _ (hmem t (by omega)), history_succ]
    rfl
  · intro i _ _
    by_cases he : i = headHistory M input origin height
    · rw [he, accepting_at_head]
      exact hhalt
    · simp [acceptingCell, encodeCell_snd_ne _ _ _ he]

theorem headHistory_bound (M : Machine Γ Λ) (input : List Γ) (origin : ℤ) (n : ℕ) :
    origin - n ≤ headHistory M input origin n ∧ headHistory M input origin n ≤ origin + n := by
  induction n with
  | zero => simp [headHistory]
  | succ n ih =>
    simp only [headHistory, nextPosition, Nat.cast_succ]
    split <;> omega

theorem headHistory_pad (M : Machine Γ Λ) (input : List Γ) (origin : ℤ) (n : ℕ)
    (halt : TM0.step M (history M input n) = none) (k : ℕ) :
    headHistory M input origin (n+k) = headHistory M input origin n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hc : history M input (n+k) = history M input n :=
      terminal_iterate_pad M _ n halt k
    have hh : M (history M input n).q (history M input n).Tape.head = none := by
      cases he : M (history M input n).q (history M input n).Tape.head <;>
        simp_all [TM0.step]
    rw [← Nat.add_assoc]
    change nextPosition M (history M input (n+k)) (headHistory M input origin (n+k)) = _
    rw [hc, ih]
    simp [nextPosition, hh]

/-- Once the machine halts in n steps, arbitrarily tall rectangles with
both walls at distance at least n admit the same trace with halted padding. -/
theorem padded_rectangles (M : Machine Γ Λ) (input : List Γ) (origin lo hi : ℤ) (n height : ℕ)
    (hh : TM0.step M (history M input n) = none) (ht : n ≤ height)
    (hl : lo ≤ origin - n) (hr : origin + n ≤ hi) :
    ∃ rows, LegalRectangle M input origin lo hi height rows := by
  refine ⟨_, realized_rectangle M input origin lo hi height ?_ ?_⟩
  · intro t _
    by_cases htn : t ≤ n
    · have h := headHistory_bound M input origin t
      omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ t)
      rw [headHistory_pad M input origin n hh k]
      have h := headHistory_bound M input origin n
      omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    change TM0.step M ((latchedStep M)^[n+k] (TM0.init input)) = none
    rw [terminal_iterate_pad M _ n hh k]
    exact hh

end Papers.LowTotalDegree.BCSHalting.TableauTM0
