import Papers.LowTotalDegree.BCSHalting.TableauPeriodicCrop
import Mathlib.Tactic

/-! The separator-only computation rule of Halting-LCS §4.1. The origin is
marked precisely when it lies at a separator intersection. The old Robinson,
crossing-signal and bottom input-scan layers are absent. The machine input
is blank except for one left-end tape mark. -/

namespace HaltingLCS.SeparatorTableau

open Papers.LowTotalDegree.BCSHalting
open Turing TableauTM0 PeriodicGridSignals

abbrev Site (Γ Λ : Type) := Bool × Bool × Cell Γ Λ

namespace Site

variable {Γ Λ : Type}
def v (s : Site Γ Λ) : Bool := s.1
def h (s : Site Γ Λ) : Bool := s.2.1
def cell (s : Site Γ Λ) : Cell Γ Λ := s.2.2
def marked (s : Site Γ Λ) : Bool := s.v && s.h

end Site

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

def bottomCell (left : Γ) (wall : Bool) : Cell Γ Λ :=
  if wall then (left, some default) else (default, none)

/-- a,b,c are the lower-row left, center and right cells; e is above b.
The first interior cell on the top row must carry an actual accepting head. -/
def Local (M : TM0.Machine Γ Λ) (left : Γ) (a b c e : Site Γ Λ) : Prop :=
  b.v = e.v ∧ b.h = c.h ∧
  (b.v = true → c.v = false) ∧ (b.h = true → e.h = false) ∧
  (b.h = true → b.v = false → e.cell = bottomCell left a.v) ∧
  (b.v = false → b.h = false → e.h = false →
    noExit M a.v c.v b.cell = true ∧
      e.cell = nextCell M (sentinel a.cell a.v) b.cell (sentinel c.cell c.v)) ∧
  (b.v = false → b.h = false → e.h = true → a.v = true →
    b.cell.2.isSome = true ∧ acceptingCell M b.cell = true)

set_option synthInstance.maxSize 1024 in
instance [DecidableEq Γ] [DecidableEq Λ] (M : TM0.Machine Γ Λ) (left : Γ)
    (a b c e : Site Γ Λ) : Decidable (Local M left a b c e) := by
  unfold Local
  infer_instance

def At (M : TM0.Machine Γ Λ) (left : Γ) (s : ℤ → ℤ → Site Γ Λ) (x y : ℤ) : Prop :=
  Local M left (s (x - 1) y) (s x y) (s (x + 1) y) (s x (y + 1))

def MarkedPlane (M : TM0.Machine Γ Λ) (left : Γ) : Prop :=
  ∃ (s : ℤ → ℤ → Site Γ Λ) (m n : ℕ), 0 < m ∧ 0 < n ∧
    (∀ x y, s (x + m) y = s x y) ∧ (∀ x y, s x (y + n) = s x y) ∧
    (∀ x y, At M left s x y) ∧ (s 0 0).marked = true

/-- The exact finite accepting certificate: start beside the left seam on a
marked blank tape, obey all guards and steps, and accept again there. -/
structure AcceptingRectangle (M : TM0.Machine Γ Λ) (left : Γ) (lo hi : ℤ) (height : ℕ)
    (rows : ℕ → ℤ → Cell Γ Λ) : Prop where
  nonempty : lo ≤ hi
  bottom : ∀ i, lo ≤ i → i ≤ hi → rows 0 i = encodeCell (TM0.init [left]) lo i
  guard : ∀ t, t < height → ∀ i, lo ≤ i → i ≤ hi →
    noExit M (decide (i = lo)) (decide (i = hi)) (rows t i) = true
  step : ∀ t, t < height → ∀ i, lo ≤ i → i ≤ hi → rows (t+1) i =
    nextCell M (sentinel (rows t (i-1)) (decide (i = lo))) (rows t i)
      (sentinel (rows t (i+1)) (decide (i = hi)))
  top : (rows height lo).2.isSome = true ∧ acceptingCell M (rows height lo) = true

theorem AcceptingRectangle.decode {M : TM0.Machine Γ Λ} {left : Γ} {lo hi : ℤ} {height : ℕ}
    {rows : ℕ → ℤ → Cell Γ Λ} (R : AcceptingRectangle M left lo hi height rows)
    (t : ℕ) (ht : t ≤ height) :
    let h := headHistory M [left] lo t
    (lo ≤ h ∧ h ≤ hi) ∧ ∀ i, lo ≤ i → i ≤ hi →
      rows t i = encodeCell (history M [left] t) h i := by
  induction t with
  | zero => exact ⟨⟨le_rfl, R.nonempty⟩, R.bottom⟩
  | succ t ih =>
    obtain ⟨hpos, hrow⟩ := ih (by omega)
    let h := headHistory M [left] lo t
    have hlt : t < height := by omega
    have hg := R.guard t hlt h hpos.1 hpos.2
    rw [hrow h hpos.1 hpos.2] at hg
    refine ⟨nextPosition_mem M (history M [left] t) lo hi h hpos hg, ?_⟩
    intro i hlo hhi
    have left_eq :
        sentinel (rows t (i-1)) (decide (i = lo)) =
          sentinel (encodeCell (history M [left] t) h (i-1)) (decide (i = lo)) := by
      by_cases he : i = lo
      · simp [sentinel, he]
      · rw [hrow _ (by omega) (by omega)]
    have right_eq :
        sentinel (rows t (i+1)) (decide (i = hi)) =
          sentinel (encodeCell (history M [left] t) h (i+1)) (decide (i = hi)) := by
      by_cases he : i = hi
      · simp [sentinel, he]
      · rw [hrow _ (by omega) (by omega)]
    rw [R.step t hlt i hlo hhi, left_eq, right_eq, hrow i hlo hhi,
      nextCell_bounded M _ lo hi h i hpos, history_succ]
    rfl

theorem AcceptingRectangle.accepts_at_left {M : TM0.Machine Γ Λ} {left : Γ}
    {lo hi : ℤ} {height : ℕ} {rows : ℕ → ℤ → Cell Γ Λ}
    (R : AcceptingRectangle M left lo hi height rows) :
    headHistory M [left] lo height = lo ∧ TM0.step M (history M [left] height) = none := by
  obtain ⟨_, hrow⟩ := R.decode height le_rfl
  have hcell := hrow lo le_rfl R.nonempty
  have hsome := R.top.1
  rw [hcell] at hsome
  have hret : headHistory M [left] lo height = lo := by
    by_contra hne
    rw [encodeCell_snd_ne _ _ _ (Ne.symm hne)] at hsome
    contradiction
  have hacc := R.top.2
  rw [hcell, hret, accepting_at_head] at hacc
  exact ⟨hret, hacc⟩

theorem AcceptingRectangle.halts {M : TM0.Machine Γ Λ} {left : Γ}
    {lo hi : ℤ} {height : ℕ} {rows : ℕ → ℤ → Cell Γ Λ}
    (R : AcceptingRectangle M left lo hi height rows) : (TM0.eval M [left]).Dom :=
  (terminal_iterate_iff_dom M [left]).1 ⟨height, R.accepts_at_left.2⟩

theorem encode_bottomCell (left : Γ) (lo i : ℤ) (hi : lo ≤ i) :
    encodeCell (TM0.init (Λ := Λ) [left]) lo i = bottomCell left (decide (i = lo)) := by
  let n := (i - lo).toNat
  have hn : (n : ℤ) = i - lo := Int.toNat_of_nonneg (by omega)
  have hsym := init_symbol_nonnegative (Λ := Λ) [left] n
  -- The first symbol is explicitly marked; all other cells are blank.
  by_cases he : i = lo
  · have hn₀ : n = 0 := by omega
    apply Prod.ext
    · change (TM0.init (Λ := Λ) [left]).Tape.nth (i - lo) = _
      have hsym' := hsym
      change (TM0.init (Λ := Λ) [left]).Tape.nth ((n : ℤ) - 0) = _ at hsym'
      rw [sub_zero, hn, hn₀] at hsym'
      simpa [bottomCell, he] using hsym'
    · simp [encodeCell, bottomCell, he, TM0.init]
  · have hn₀ : n ≠ 0 := by omega
    apply Prod.ext
    · change (TM0.init (Λ := Λ) [left]).Tape.nth (i - lo) = _
      have hsym' := hsym
      change (TM0.init (Λ := Λ) [left]).Tape.nth ((n : ℤ) - 0) = _ at hsym'
      rw [sub_zero, hn] at hsym'
      obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      rw [hj, List.getD_cons_succ, List.getD_nil] at hsym'
      simpa [bottomCell, he] using hsym'
    · simp [encodeCell, bottomCell, he]

section Crop

variable {M : TM0.Machine Γ Λ} {left : Γ} {s : ℤ → ℤ → Site Γ Λ}

def Col (s : ℤ → ℤ → Site Γ Λ) (x : ℤ) : Prop := (s x 0).v = true
def Row (s : ℤ → ℤ → Site Γ Λ) (y : ℤ) : Prop := (s 0 y).h = true

theorem v_true (hs : ∀ x y, At M left s x y) (x y : ℤ) :
    (s x y).v = true ↔ Col s x := by
  unfold Col
  rw [TableauPeriodicCrop.constant_of_adjacent (fun j => (s x j).v) (fun j => (hs x j).1) y]

theorem h_true (hs : ∀ x y, At M left s x y) (x y : ℤ) :
    (s x y).h = true ↔ Row s y := by
  unfold Row
  rw [TableauPeriodicCrop.constant_of_adjacent (fun i => (s i y).h) (fun i => (hs i y).2.1) x]

theorem v_false (hs : ∀ x y, At M left s x y) (x y : ℤ) :
    (s x y).v = false ↔ ¬ Col s x := by
  rw [← v_true hs x y]
  cases (s x y).v <;> decide

theorem h_false (hs : ∀ x y, At M left s x y) (x y : ℤ) :
    (s x y).h = false ↔ ¬ Row s y := by
  rw [← h_true hs x y]
  cases (s x y).h <;> decide

/-- Crop the open strips using the actual local rule, including both wall guards
and the first-column conditions at the bottom and top. -/
theorem crop (hs : ∀ x y, At M left s x y) (v : OpenStrip (Col s)) (h : OpenStrip (Row s)) :
    AcceptingRectangle M left v.lo v.hi (h.hi - h.lo).toNat
      (fun t i => (s i (h.lo + t)).cell) := by
  let tmax := (h.hi - h.lo).toNat
  have htmax : (tmax : ℤ) = h.hi - h.lo := Int.toNat_of_nonneg (by have := h.nonempty; omega)
  have hL (i y : ℤ) (hil : v.lo ≤ i) (hir : i ≤ v.hi) :
      (s (i - 1) y).v = decide (i = v.lo) := by
    by_cases hi : i = v.lo
    · subst i
      rw [decide_eq_true rfl]
      exact (v_true hs _ _).mpr v.left_seam
    · rw [decide_eq_false hi]
      exact (v_false hs _ _).mpr (v.interior _ (by omega) (by omega))
  have hR (i y : ℤ) (hil : v.lo ≤ i) (hir : i ≤ v.hi) :
      (s (i + 1) y).v = decide (i = v.hi) := by
    by_cases hi : i = v.hi
    · subst i
      rw [decide_eq_true rfl]
      exact (v_true hs _ _).mpr v.right_seam
    · rw [decide_eq_false hi]
      exact (v_false hs _ _).mpr (v.interior _ (by omega) (by omega))
  have update (t : ℕ) (ht : t < tmax) (i : ℤ) (hil : v.lo ≤ i) (hir : i ≤ v.hi) :=
    (hs i (h.lo + t)).2.2.2.2.2.1
      ((v_false hs _ _).mpr (v.interior i hil hir))
      ((h_false hs _ _).mpr (h.interior _ (by omega) (by omega)))
      ((h_false hs _ _).mpr (h.interior _ (by omega) (by omega)))
  refine ⟨v.nonempty, ?_, ?_, ?_, ?_⟩
  · intro i hil hir
    have hbot := (hs i (h.lo - 1)).2.2.2.2.1
      ((h_true hs _ _).mpr h.left_seam) ((v_false hs _ _).mpr (v.interior i hil hir))
    change (s i (h.lo - 1 + 1)).cell = bottomCell left (s (i - 1) (h.lo - 1)).v at hbot
    rw [sub_add_cancel, hL i _ hil hir, ← encode_bottomCell left v.lo i hil] at hbot
    simpa only [Nat.cast_zero, add_zero] using hbot
  · intro t ht i hil hir
    have hu := (update t ht i hil hir).1
    change noExit M (s (i - 1) (h.lo + t)).v (s (i + 1) (h.lo + t)).v
      (s i (h.lo + t)).cell = true at hu
    rwa [hL i _ hil hir, hR i _ hil hir] at hu
  · intro t ht i hil hir
    have hu := (update t ht i hil hir).2
    change (s i (h.lo + t + 1)).cell = nextCell M
      (sentinel (s (i - 1) (h.lo + t)).cell (s (i - 1) (h.lo + t)).v)
      (s i (h.lo + t)).cell
      (sentinel (s (i + 1) (h.lo + t)).cell (s (i + 1) (h.lo + t)).v) at hu
    rw [hL i _ hil hir, hR i _ hil hir] at hu
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hu
  · have htop := (hs v.lo h.hi).2.2.2.2.2.2
      ((v_false hs _ _).mpr (v.interior v.lo le_rfl v.nonempty))
      ((h_false hs _ _).mpr (h.interior h.hi h.nonempty le_rfl))
      ((h_true hs _ _).mpr h.right_seam) ((v_true hs _ _).mpr v.left_seam)
    have hy : h.lo + (tmax : ℤ) = h.hi := by omega
    simpa only [tmax] using (show ((s v.lo (h.lo + (tmax : ℤ))).cell.2.isSome = true) ∧
        acceptingCell M (s v.lo (h.lo + (tmax : ℤ))).cell = true from hy.symm ▸ htop)

theorem marked_plane_rectangle {M : TM0.Machine Γ Λ} {left : Γ}
    (hp : MarkedPlane M left) :
    ∃ lo hi height rows, AcceptingRectangle M left lo hi height rows := by
  obtain ⟨s, m, n, hm, hn, hx, hy, hs, hmark⟩ := hp
  have hcols : Col s 0 := (Bool.and_eq_true_iff.mp hmark).1
  have hrows : Row s 0 := (Bool.and_eq_true_iff.mp hmark).2
  have cv (i : ℤ) (hi : Col s i) : ¬ Col s (i + 1) :=
    (v_false hs (i + 1) 0).mp ((hs i 0).2.2.1 hi)
  have ch (j : ℤ) (hj : Row s j) : ¬ Row s (j + 1) :=
    (h_false hs 0 (j + 1)).mp ((hs 0 j).2.2.2.1 hj)
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v⟩ := openStrip_of_seam 0 m hcols
        (fun x hx₀ => by change (s (x + ((m + 1 : ℕ) : ℤ)) 0).v = true; rw [hx]; exact hx₀) cv
      obtain ⟨h⟩ := openStrip_of_seam 0 n hrows
        (fun y hy₀ => by change (s 0 (y + ((n + 1 : ℕ) : ℤ))).h = true; rw [hy]; exact hy₀) ch
      exact ⟨v.lo, v.hi, (h.hi - h.lo).toNat, _, crop hs v h⟩

theorem halts_of_marked_plane {M : TM0.Machine Γ Λ} {left : Γ}
    (hp : MarkedPlane M left) : (TM0.eval M [left]).Dom := by
  obtain ⟨_, _, _, _, R⟩ := marked_plane_rectangle hp
  exact R.halts

end Crop
end HaltingLCS.SeparatorTableau

#print axioms HaltingLCS.SeparatorTableau.AcceptingRectangle.decode
#print axioms HaltingLCS.SeparatorTableau.AcceptingRectangle.accepts_at_left
#print axioms HaltingLCS.SeparatorTableau.marked_plane_rectangle
#print axioms HaltingLCS.SeparatorTableau.halts_of_marked_plane
