module

public import Papers.LowTotalDegree.BCSHalting.TableauPeriodicRules

/-! Periodize a finite accepting tableau inside a square seam grid.
Seams break Robinson adjacency only where the local rule explicitly
allows it, so an ordinary Robinson plane supplies each square's crop. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TableauPeriodicFill

open Turing TableauTM0 TableauPeriodicRules PeriodicGridSignals
open Cslib.WangTile.Robinson (IndexPlane)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  {M : TM0.Machine Γ Λ} {input : List Γ}

theorem residue_succ {L x : ℤ} (hL : 2 ≤ L) :
    (x + 1) % L = if x % L + 1 < L then x % L + 1 else 0 := by
  have h0 := Int.emod_nonneg x (by omega : L ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by omega : 0 < L)
  rw [← Int.emod_add_emod]
  split <;> rename_i he
  · exact Int.emod_eq_of_lt (by omega) he
  · rw [show x % L + 1 = L by omega, Int.emod_self]

theorem residue_succ_zero {L x : ℤ} (hL : 2 ≤ L) (hx : x % L = 0) :
    (x + 1) % L = 1 := by
  rw [residue_succ hL, hx]
  simp [show (1 : ℤ) < L by omega]

theorem residue_succ_interior {L x : ℤ} (hL : 2 ≤ L) (hx : (x + 1) % L ≠ 0) :
    (x + 1) % L = x % L + 1 := by
  have h := residue_succ (x := x) hL
  by_cases he : x % L + 1 < L
  · exact h.trans (ite_eq_left he)
  · exact (hx (h.trans (ite_eq_right he))).elim

theorem residue_pred_of_pos {L x : ℤ} (hL : 2 ≤ L) (hx : x % L ≠ 0) :
    (x - 1) % L = x % L - 1 := by
  have h' : (x - 1 + 1) % L ≠ 0 := by rwa [sub_add_cancel]
  have h := residue_succ_interior (x := x - 1) hL h'
  rw [sub_add_cancel] at h
  omega

theorem residue_succ_seam {L x : ℤ} (hL : 2 ≤ L) :
    (x + 1) % L = 0 ↔ x % L = L - 1 := by
  have h0 := Int.emod_nonneg x (by omega : L ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by omega : 0 < L)
  rw [residue_succ hL]
  split <;> omega

def signalBit (L x y : ℤ) : Bool :=
  decide (0 < x % L ∧ (y % L = 0 ∨ x % L < y % L))

theorem signalBit_true (L x y : ℤ) : signalBit L x y = true ↔ squareSignal L x y := by
  rw [signalBit, decide_eq_true_eq]
  rfl

def fill (L : ℤ) (P : IndexPlane) (rows : ℕ → ℤ → Cell Γ Λ)
    (phase : ℕ → Option (Fin (input.length + 1))) (x y : ℤ) : Site Γ Λ input.length :=
  let u := x % L
  let v := y % L
  (decide (u = 0), decide (v = 0), signalBit L x y, signalBit L y x,
    P.index u v, rows (v - 1).toNat u,
    if u = 0 then some (Fin.last input.length) else phase (u - 1).toNat)

omit [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ] in
theorem fill_period_x (L : ℤ) (P : IndexPlane) (rows : ℕ → ℤ → Cell Γ Λ)
    (phase : ℕ → Option (Fin (input.length + 1))) (x y : ℤ) :
    fill L P rows phase (x + L) y = fill L P rows phase x y := by
  simp [fill, signalBit]

omit [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ] in
theorem fill_period_y (L : ℤ) (P : IndexPlane) (rows : ℕ → ℤ → Cell Γ Λ)
    (phase : ℕ → Option (Fin (input.length + 1))) (x y : ℤ) :
    fill L P rows phase x (y + L) = fill L P rows phase x y := by
  simp [fill, signalBit]

omit [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ] in
theorem left_wall (L x y : ℤ) (hL : 2 ≤ L) (hx : x % L ≠ 0)
    (P : IndexPlane) (rows : ℕ → ℤ → Cell Γ Λ) (phase : ℕ → Option (Fin (input.length + 1))) :
    (fill L P rows phase (x - 1) y).v = decide (x % L = 1) := by
  simp only [fill, Site.v, residue_pred_of_pos hL hx]
  simp only [show (x % L - 1 = 0) ↔ (x % L = 1) by omega]

omit [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ] in
theorem right_wall (L x y : ℤ) (hL : 2 ≤ L)
    (P : IndexPlane) (rows : ℕ → ℤ → Cell Γ Λ) (phase : ℕ → Option (Fin (input.length + 1))) :
    (fill L P rows phase (x + 1) y).v = decide (x % L = L - 1) := by
  simp only [fill, Site.v, residue_succ_seam hL]

/-- The crop can use a single seam column and row per period; the entire
interior follows the exact finite accepting tableau. -/
theorem fill_valid (L : ℤ) (hL : 2 ≤ L) (P : IndexPlane)
    {o : ℤ} {rows : ℕ → ℤ → Cell Γ Λ}
    (R : LegalRectangle M input o 1 (L - 1) (L - 2).toNat rows)
    (hfit : (input.length : ℤ) ≤ L - o) :
    ∃ phase : ℕ → Option (Fin (input.length + 1)), ∀ x y, At M input (fill L P rows phase) x y := by
  obtain ⟨phase, hfirst, hlast, hstream⟩ :=
    TableauBottomTM0.encode_strip (Λ := Λ) input 1 (L - 1) o R.origin_mem (by omega)
  refine ⟨phase, ?_⟩
  intro x y
  change Local M input _ _ _ _ _ _
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [fill, Site.v, decide_eq_true_eq, decide_eq_false_iff_not]
    intro hx
    rw [residue_succ_zero hL hx]
    omega
  · simp only [fill, Site.h, decide_eq_true_eq, decide_eq_false_iff_not]
    intro hy
    rw [residue_succ_zero hL hy]
    omega
  · simpa only [fill, Site.v, Site.h, Site.east, signalBit_true,
      decide_eq_true_eq, decide_eq_false_iff_not]
      using (squareSignal_crossing L hL).1 x y
  · simpa only [fill, Site.v, Site.h, Site.east, signalBit_true,
      decide_eq_true_eq, decide_eq_false_iff_not]
      using (squareSignal_crossing L hL).2 x y
  · simpa only [fill, Site.v, Site.h, Site.north, signalBit_true,
      decide_eq_true_eq, decide_eq_false_iff_not]
      using (squareSignal_crossing L hL).1 y x
  · simpa only [fill, Site.v, Site.h, Site.north, signalBit_true,
      decide_eq_true_eq, decide_eq_false_iff_not]
      using (squareSignal_crossing L hL).2 y x
  · simp only [fill, Site.v, Site.h, Site.index, decide_eq_false_iff_not]
    intro _ hx _
    rw [residue_succ_interior hL hx]
    exact P.horizontal _ _
  · simp only [fill, Site.v, Site.h, Site.index, decide_eq_false_iff_not]
    intro _ _ hy
    rw [residue_succ_interior hL hy]
    exact P.vertical _ _
  · intro hx hy hy'
    change decide (x % L = 0) = false at hx
    change decide (y % L = 0) = false at hy
    change decide ((y + 1) % L = 0) = false at hy'
    have hx₀ := of_decide_eq_false hx
    have hy₀ := of_decide_eq_false hy
    have hy₁ := of_decide_eq_false hy'
    have hxBounds : 0 ≤ x % L ∧ x % L < L := ⟨Int.emod_nonneg x (by omega : L ≠ 0),
      Int.emod_lt_of_pos x (by omega : 0 < L)⟩
    have hyBounds : 0 ≤ y % L ∧ y % L < L := ⟨Int.emod_nonneg y (by omega : L ≠ 0),
      Int.emod_lt_of_pos y (by omega : 0 < L)⟩
    let t := (y % L - 1).toNat
    have hyt : (t : ℤ) = y % L - 1 := Int.toNat_of_nonneg (by omega)
    have hNext := residue_succ_interior hL hy₁
    have hUp := Int.emod_lt_of_pos (y + 1) (by omega : 0 < L)
    have ht : t < (L - 2).toNat := by omega
    rw [left_wall L x y hL hx₀, right_wall L x y hL]
    refine ⟨R.guard t ht _ (by omega) (by omega), ?_⟩
    have hh := R.step t ht (x % L) (by omega) (by omega)
    have ht' : ((y + 1) % L - 1).toNat = t + 1 := by omega
    have hl :
        sentinel (fill L P rows phase (x - 1) y).cell (decide (x % L = 1)) =
          sentinel (rows t (x % L - 1)) (decide (x % L = 1)) := by
      simp only [fill, Site.cell, residue_pred_of_pos hL hx₀, t]
    have hr :
        sentinel (fill L P rows phase (x + 1) y).cell (decide (x % L = L - 1)) =
          sentinel (rows t (x % L + 1)) (decide (x % L = L - 1)) := by
      by_cases hz : x % L = L - 1
      · rw [decide_eq_true hz]
        rfl
      · have hne : (x + 1) % L ≠ 0 := fun hh => hz ((residue_succ_seam hL).mp hh)
        simp only [fill, Site.cell, residue_succ_interior hL hne, t]
    rw [hl, hr]
    simpa only [fill, Site.cell, ht', t] using hh
  · simp only [fill, Site.v, Site.h, Site.cell, decide_eq_true_eq, decide_eq_false_iff_not]
    intro hx _ hy
    have he := (residue_succ_seam hL).mp hy
    have hxBounds : 0 ≤ x % L ∧ x % L < L := ⟨Int.emod_nonneg x (by omega : L ≠ 0),
      Int.emod_lt_of_pos x (by omega : 0 < L)⟩
    rw [he, show L - 1 - 1 = L - 2 by omega]
    exact R.top _ (by omega) (by omega)
  · simp only [fill, Site.h, Site.v, Site.phase, Site.cell,
      decide_eq_true_eq, decide_eq_false_iff_not]
    intro hy hx
    have hNextY := residue_succ_zero hL hy
    have hX := residue_pred_of_pos hL hx
    have hxBounds : 0 ≤ x % L ∧ x % L < L := ⟨Int.emod_nonneg x (by omega : L ≠ 0),
      Int.emod_lt_of_pos x (by omega : 0 < L)⟩
    simp only [ite_eq_right hx, hNextY, sub_self, Int.toNat_zero]
    refine ⟨?_, ?_, ?_⟩
    · intro hxl
      rw [hX] at hxl
      rw [hxl, Int.toNat_zero, hfirst]
    · let j := (x % L - 1).toNat
      have hj : j < (L - 1 - 1 + 1).toNat := by omega
      have he := hstream j hj
      have hJ : 1 + (j : ℤ) = x % L := by omega
      rw [hJ] at he
      rw [R.bottom _ (by omega) (by omega)]
      by_cases hr : (x + 1) % L = 0
      · have hxr := (residue_succ_seam hL).mp hr
        have he' : j + 1 = (L - 1 - 1 + 1).toNat := by omega
        rw [he', hlast] at he
        rw [ite_eq_left hr]
        exact he
      · have hxr := residue_succ_interior hL hr
        have he' : ((x + 1) % L - 1).toNat = j + 1 := by omega
        rw [ite_eq_right hr, he']
        exact he
    · intro hr
      rw [ite_eq_left hr]

end Papers.LowTotalDegree.BCSHalting.TableauPeriodicFill
