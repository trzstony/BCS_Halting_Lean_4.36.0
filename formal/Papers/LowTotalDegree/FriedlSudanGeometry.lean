module

public import Papers.LowTotalDegree.FriedlSudanGrid
public import Papers.LowTotalDegree.FriedlSudanAxis
import Mathlib.Tactic

/-! The actual bilinear-surface disagreement bound for the low-error self-correction. -/

@[expose] public section

namespace Papers.LowTotalDegree.FriedlSudanProof

open Finset Polynomial FriedlSudanSampling TracialSignDecoding
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V] {d : ℕ}

local notation "Desc" => V × V
local notation "Grid" => Desc × Desc

noncomputable def lineError (f : V → F) (fit : Desc → F[X]) (w : Desc) : ℝ :=
  avg (fun t => mismatch ((fit w).eval t) (f (w.1 + t • w.2)))

noncomputable def anchorError (f : V → F) (fit : Desc → F[X]) (w : Desc) : ℝ :=
  mismatch ((fit w).eval 0) (f w.1)

omit [Field F] [Fintype F] in
private lemma mismatch_bounds (a b : F) : 0 ≤ mismatch a b ∧ mismatch a b ≤ 1 := by
  unfold mismatch
  split_ifs <;> norm_num

set_option maxHeartbeats 500000 in
-- Elaborating both orientations of the common-fit algebra needs extra heartbeats.
/-- Two original descriptor polynomials with an independent common origin disagree at 0
with probability at most half the original test loss. -/
theorem oracle_disagreement_le (f : V → F) (fit : Desc → F[X])
    (hfield : 3200 * (d + 1) ≤ Fintype.card F) (hdeg : ∀ w, (fit w).natDegree ≤ d)
    (hmin : ∀ w (q : F[X]), q.natDegree ≤ d →
      avg (fun t => mismatch ((fit w).eval t) (f (w.1 + t • w.2))) ≤
        avg (fun t => mismatch (q.eval t) (f (w.1 + t • w.2))))
    (heq : avg (anchorError f fit) = avg (lineError f fit))
    (hsmall : avg (lineError f fit) ≤ 1 / 100) :
    avg (fun x : V => avg (fun u => avg (fun v =>
      mismatch ((fit (x,u)).eval 0) ((fit (x,v)).eval 0)))) ≤ avg (lineError f fit) / 2 := by
  classical
  let bad (p : Grid) := (fit (p.1.1,p.2.1)).eval 0 ≠ (fit (p.1.1,p.1.2)).eval 0
  have hgood (p : Grid)
      (hgr : avg (fun a : F => lineError f fit (row a p)) < 1 / 16)
      (hgc : avg (fun a : F => lineError f fit (col a p)) < 1 / 16)
      (hhr : avg (fun a : F => anchorError f fit (row a p)) < 1 / 16)
      (hhc : avg (fun a : F => anchorError f fit (col a p)) < 1 / 16) : ¬ bad p := by
    let rr (a : F) := fit (row a p)
    let cc (b : F) := fit (col b p)
    let tab (a b : F) := f ((row a p).1 + b • (row a p).2)
    have hc' : avg (fun b => avg (fun a => mismatch ((cc b).eval a) (tab a b))) < 1 / 16 := by
      unfold cc tab
      simp only [row_col_eval_eq]
      exact hgc
    obtain ⟨Q, hQx, hQy, hrow, hcol⟩ := good_grid_fit rr cc tab hfield
      (fun a => hdeg _) (fun b => hdeg _) hgr hc'
    have hmin' (w : Desc) (q : F[X]) (hq : q.natDegree ≤ d) :
        errors (fit w).eval (fun t => f (w.1 + t • w.2)) ≤
          errors q.eval (fun t => f (w.1 + t • w.2)) := by
      have he := hmin w q hq
      simp only [avg_errors] at he
      have hq0 : (0 : ℝ) < Fintype.card F := by positivity
      exact_mod_cast ((div_le_div_iff_of_pos_right hq0).mp he)
    have hcolumn (b a : F) :
        tab a b = f ((col b p).1 + a • (col b p).2) := by
      unfold tab
      rw [row_col_eval_eq]
    have hAxis : (cc 0).eval 0 = (rr 0).eval 0 := by
      apply axis_pair_eq_of_common_grid (fun b a => tab a b) cc rr Q hfield
        (hdeg _) (hdeg _) ?_ ?_ hQx hQy hcol hrow ?_ ?_
      · intro q hq
        simp only [hcolumn]
        exact hmin' _ _ hq
      · intro q hq
        exact hmin' _ _ hq
      · simp only [hcolumn, zero_smul, add_zero]
        simpa only [cc, anchorError, mismatch, ite_not] using hhc
      · change avg (fun a => if (rr a).eval 0 ≠ f ((row a p).1 + 0 • (row a p).2)
          then 1 else 0) < 1 / 16
        simp only [zero_smul, add_zero]
        simpa only [rr, anchorError, mismatch, ite_not] using hhr
    have hr0 : row (0 : F) p = p.1 := by simp [row]
    have hc0 : col (0 : F) p = (p.1.1,p.2.1) := by simp [col, row, swapDirections]
    have hcx := congrArg (fun w => (fit w).eval 0) hc0
    have hrx := congrArg (fun w => (fit w).eval 0) hr0
    exact fun hn => hn (hcx.symm.trans (hAxis.trans hrx))
  have he :=
    fourTests_disagreement_le (lineError f fit) (anchorError f fit)
      (fun w => (le_of_eq (avg_const (A := F) 0).symm).trans
        (avg_mono (fun t => (mismatch_bounds ((fit w).eval t) _).1)))
      (fun w => (avg_mono (fun _ => (mismatch_bounds _ _).2)).trans_eq (avg_const 1))
      (fun _ => (mismatch_bounds _ _).1) (fun _ => (mismatch_bounds _ _).2) heq hsmall
      (by omega) bad hgood
  rw [← avg_axes (fun x u v => mismatch ((fit (x,u)).eval 0) ((fit (x,v)).eval 0))]
  refine le_trans (le_of_eq (congrArg avg (funext fun p : Grid => ?_))) he
  by_cases hp : bad p <;> simp [bad, mismatch] at hp ⊢

end Papers.LowTotalDegree.FriedlSudanProof
