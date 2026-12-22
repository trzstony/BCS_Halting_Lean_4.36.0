import SeparatorTableau
import Papers.LowTotalDegree.BCSHalting.TableauPeriodicFill

/-! Repeat an exact accepting certificate with one separator in each period.
Only modular-coordinate lemmas from the old fill are used. -/

namespace HaltingLCS.SeparatorPeriodicFill

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.SeparatorTableau
open Turing TableauTM0
open TableauPeriodicFill (residue_succ_zero residue_succ_interior residue_pred_of_pos residue_succ_seam)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

private theorem decide_same {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · rw [decide_eq_true hp, decide_eq_true (h.mp hp)]
  · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.mpr hq))]

omit [Inhabited Γ] [Inhabited Λ] in
def fill (w z lo : ℤ) (rows : ℕ → ℤ → Cell Γ Λ) (x y : ℤ) : Site Γ Λ :=
  (decide (x % w = 0), decide (y % z = 0), rows (y % z - 1).toNat (lo + (x % w - 1)))

theorem fill_valid {M : TM0.Machine Γ Λ} {left : Γ} {lo hi : ℤ} {height : ℕ}
    {rows : ℕ → ℤ → Cell Γ Λ} (R : AcceptingRectangle M left lo hi height rows) :
    ∀ x y, At M left (fill (hi - lo + 2) ((height : ℤ) + 2) lo rows) x y := by
  let w := hi - lo + 2
  let z := (height : ℤ) + 2
  have hw : 2 ≤ w := by have := R.nonempty; dsimp [w]; omega
  have hz : 2 ≤ z := by dsimp [z]; omega
  intro x y
  let s := fill w z lo rows
  let col := lo + (x % w - 1)
  have hxBounds : 0 ≤ x % w ∧ x % w < w :=
    ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
  have hyBounds : 0 ≤ y % z ∧ y % z < z :=
    ⟨Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y (by omega)⟩
  have col_mem (hx : x % w ≠ 0) : lo ≤ col ∧ col ≤ hi := by dsimp [col, w] at *; omega
  have hleft (hx : x % w ≠ 0) : (s (x - 1) y).v = decide (col = lo) := by
    change decide ((x - 1) % w = 0) = _
    rw [residue_pred_of_pos hw hx]
    exact decide_same (show x % w - 1 = 0 ↔ col = lo by dsimp [col]; omega)
  have hright : (s (x + 1) y).v = decide (col = hi) := by
    change decide ((x + 1) % w = 0) = _
    exact decide_same ((residue_succ_seam hw).trans
      (show x % w = w - 1 ↔ col = hi by dsimp [col, w]; omega))
  change Local M left (s (x - 1) y) (s x y) (s (x + 1) y) (s x (y + 1))
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change decide (x % w = 0) = true → decide ((x + 1) % w = 0) = false
    intro hx
    rw [residue_succ_zero hw (of_decide_eq_true hx)]
    exact decide_eq_false (by omega)
  · change decide (y % z = 0) = true → decide ((y + 1) % z = 0) = false
    intro hy
    rw [residue_succ_zero hz (of_decide_eq_true hy)]
    exact decide_eq_false (by omega)
  · intro hy hx
    have hy₀ : y % z = 0 := of_decide_eq_true hy
    have hx₀ : x % w ≠ 0 := of_decide_eq_false hx
    rw [hleft hx₀, ← encode_bottomCell left _ _ (col_mem hx₀).1]
    change rows (((y + 1) % z - 1).toNat) col = _
    rw [residue_succ_zero hz hy₀, sub_self, Int.toNat_zero]
    exact R.bottom col (col_mem hx₀).1 (col_mem hx₀).2
  · intro hx hy hy'
    have hx₀ : x % w ≠ 0 := of_decide_eq_false hx
    have hy₀ : y % z ≠ 0 := of_decide_eq_false hy
    have hy₁ : (y + 1) % z ≠ 0 := of_decide_eq_false hy'
    let t := (y % z - 1).toNat
    have hyt : (t : ℤ) = y % z - 1 := Int.toNat_of_nonneg (by omega)
    have hNext := residue_succ_interior hz hy₁
    have hUp := Int.emod_lt_of_pos (y + 1) (by omega : 0 < z)
    have ht : t < height := by dsimp [z] at *; omega
    rw [hleft hx₀, hright]
    refine ⟨R.guard t ht col (col_mem hx₀).1 (col_mem hx₀).2, ?_⟩
    have hrow := R.step t ht col (col_mem hx₀).1 (col_mem hx₀).2
    have ht' : ((y + 1) % z - 1).toNat = t + 1 := by omega
    have hl :
        sentinel (s (x - 1) y).cell (decide (col = lo)) =
          sentinel (rows t (col - 1)) (decide (col = lo)) := by
      simp only [s, fill, Site.cell, residue_pred_of_pos hw hx₀, t]
      rw [show lo + (x % w - 1 - 1) = col - 1 by dsimp [col]; omega]
    have hr :
        sentinel (s (x + 1) y).cell (decide (col = hi)) =
          sentinel (rows t (col + 1)) (decide (col = hi)) := by
      by_cases he : col = hi
      · rw [decide_eq_true he]
        rfl
      · have he' : (x + 1) % w ≠ 0 := by
          intro hh
          have hh' := (residue_succ_seam hw).mp hh
          exact he (by dsimp [col, w] at *; omega)
        simp only [s, fill, Site.cell, residue_succ_interior hw he', t]
        rw [show lo + (x % w + 1 - 1) = col + 1 by dsimp [col]; omega]
    rw [hl, hr]
    change rows ((y + 1) % z - 1).toNat col =
      nextCell M (sentinel (rows t (col - 1)) (decide (col = lo))) (rows t col)
        (sentinel (rows t (col + 1)) (decide (col = hi)))
    rwa [ht']
  · intro hx _ hy hwall
    have hx₀ : x % w ≠ 0 := of_decide_eq_false hx
    have he : col = lo := of_decide_eq_true ((hleft hx₀).symm.trans hwall)
    have htop : y % z = z - 1 := (residue_succ_seam hz).mp (of_decide_eq_true hy)
    have ht : (y % z - 1).toNat = height := by
      rw [htop]
      dsimp [z]
      omega
    change (rows (y % z - 1).toNat col).2.isSome = true ∧
      acceptingCell M (rows (y % z - 1).toNat col) = true
    rw [he, ht]
    exact R.top

theorem marked_plane_of_rectangle {M : TM0.Machine Γ Λ} {left : Γ} {lo hi : ℤ} {height : ℕ}
    {rows : ℕ → ℤ → Cell Γ Λ} (R : AcceptingRectangle M left lo hi height rows) :
    MarkedPlane M left := by
  let w := hi - lo + 2
  let z := (height : ℤ) + 2
  have hw : 0 < w := by have := R.nonempty; dsimp [w]; omega
  have hz : 0 < z := by dsimp [z]; omega
  have hw' : (w.toNat : ℤ) = w := Int.toNat_of_nonneg hw.le
  have hz' : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
  refine ⟨fill w z lo rows, w.toNat, z.toNat, by omega, by omega, ?_, ?_, fill_valid R, ?_⟩
  · intro x y
    rw [hw']
    simp [fill]
  · intro x y
    rw [hz']
    simp [fill]
  · simp [Site.marked, Site.v, Site.h, fill]

theorem marked_plane_iff_rectangle (M : TM0.Machine Γ Λ) (left : Γ) :
    MarkedPlane M left ↔ ∃ lo hi height rows, AcceptingRectangle M left lo hi height rows :=
  ⟨marked_plane_rectangle, fun ⟨_, _, _, _, R⟩ => marked_plane_of_rectangle R⟩

end HaltingLCS.SeparatorPeriodicFill

#print axioms HaltingLCS.SeparatorPeriodicFill.fill_valid
#print axioms HaltingLCS.SeparatorPeriodicFill.marked_plane_iff_rectangle
