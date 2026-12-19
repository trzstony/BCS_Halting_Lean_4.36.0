module

public import Papers.LowTotalDegree.FriedlSudanUnique
public import Papers.LowTotalDegree.FSBackportDegree
public import CslibFrontier.Foundations.Algebra.Polynomial.BivariateSwap
import Mathlib.Tactic

/-! Agreement on sufficiently many transverse slices forces the best fit on the other axis. -/

@[expose] public section

namespace Papers.LowTotalDegree.FriedlSudanProof

open Finset Polynomial FriedlSudanSampling

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Field F] in
open scoped Classical in
/-- A real counting average of line errors is the integer count divided by the field size. -/
theorem avg_eq_errors_div (f g : F → F) :
    avg (fun t => if f t ≠ g t then 1 else 0) = (errors f g : ℝ) / Fintype.card F := by
  unfold avg errors
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

open scoped Classical in
/-- If the axis word coming from a bivariate polynomial agrees with sufficiently many
transverse slices at the axis, and few remaining axis points disagree with their slice
prediction, the best-fit axis polynomial is exactly the bivariate polynomial's restriction. -/
theorem axis_eq_of_good_slices {d : ℕ} {p Q : Polynomial F} (axis row : F → F)
    (hfield : 3200 * (d + 1) ≤ Fintype.card F)
    (hp : p.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hmin : errors p.eval axis ≤ errors Q.eval axis)
    (good : F → Prop) [DecidablePred good]
    (hslices : Fintype.card F - (2 * Fintype.card F / 5 - 1) ≤ (univ.filter good).card)
    (hagree : ∀ i, good i → Q.eval i = row i)
    (haxis : avg (fun i => if row i ≠ axis i then 1 else 0) < 1 / 16) :
    p = Q := by
  have hs : (univ.filter good).card + (univ.filter fun i => ¬good i).card = Fintype.card F :=
    (card_filter_add_card_filter_not (s := univ) good).trans card_univ
  have hcount : errors Q.eval row ≤ (univ.filter fun i => ¬good i).card := by
    refine Finset.card_le_card fun i hi => ?_
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, fun hg => hi.2 (hagree i hg)⟩
  have hQrow : errors Q.eval row ≤ 2 * Fintype.card F / 5 := by omega
  have htri := errors_le_triangle Q.eval row axis
  have hq : (0 : ℝ) < Fintype.card F := by positivity
  rw [avg_eq_errors_div, div_lt_iff₀ hq] at haxis
  have hrow16 : 16 * errors row axis < Fintype.card F := by
    exact_mod_cast (show (16 : ℝ) * errors row axis < Fintype.card F by linarith)
  exact best_eq_of_error hp hQ axis hmin (by omega)

open scoped Polynomial.Bivariate in
open scoped Classical in
/-- The two fitted axis polynomials of a good bilinear grid agree at the origin.
Rows are indexed by their first coordinate and vary in the second coordinate. -/
theorem axis_pair_eq_of_common_grid {d : ℕ} (f : F → F → F) (r c : F → Polynomial F)
    (Q : F[X][Y]) (hfield : 3200 * (d + 1) ≤ Fintype.card F)
    (hr0 : (r 0).natDegree ≤ d) (hc0 : (c 0).natDegree ≤ d)
    (hrmin : ∀ p : Polynomial F, p.natDegree ≤ d →
      errors (r 0).eval (f 0) ≤ errors p.eval (f 0))
    (hcmin : ∀ p : Polynomial F, p.natDegree ≤ d →
      errors (c 0).eval (fun i => f i 0) ≤ errors p.eval (fun i => f i 0))
    (hQX : ∀ j, (Q.coeff j).degree < (d + 1 : ℕ))
    (hQY : Q.degree < (d + 1 : ℕ))
    (hrow : Fintype.card F - (2 * Fintype.card F / 5 - 1) ≤
      (univ.filter fun i => Q.map (evalRingHom i) = r i).card)
    (hcol : Fintype.card F - (2 * Fintype.card F / 5 - 1) ≤
      (univ.filter fun j => Q.eval (C j) = c j).card)
    (hrowAxis : avg (fun i => if (r i).eval 0 ≠ f i 0 then 1 else 0) < 1 / 16)
    (hcolAxis : avg (fun j => if (c j).eval 0 ≠ f 0 j then 1 else 0) < 1 / 16) :
    (r 0).eval 0 = (c 0).eval 0 := by
  have hdy : (Q.map (evalRingHom 0)).natDegree ≤ d := natDegree_map_le.trans (by
    simpa only [Nat.add_sub_cancel] using natDegree_le_pred_of_degree_lt hQY)
  have hdx : (Q.eval (C 0)).natDegree ≤ d := by
    rw [Bivariate.eval_C_eq_map_swap]
    apply natDegree_map_le.trans
    exact (Bivariate.natDegree_swap_le_iff _ _).mpr fun j => by
      simpa only [Nat.add_sub_cancel] using natDegree_le_pred_of_degree_lt (hQX j)
  have hr : r 0 = Q.map (evalRingHom 0) :=
    axis_eq_of_good_slices (f 0) (fun j => (c j).eval 0) hfield hr0 hdy
      (hrmin _ hdy) (fun j => Q.eval (C j) = c j) hcol (fun j hj => by
        rw [map_evalRingHom_eval, evalEval, hj]) hcolAxis
  have hc : c 0 = Q.eval (C 0) :=
    axis_eq_of_good_slices (fun i => f i 0) (fun i => (r i).eval 0) hfield hc0 hdx
      (hcmin _ hdx) (fun i => Q.map (evalRingHom i) = r i) hrow (fun i hi => by
        rw [← hi, map_evalRingHom_eval]) hrowAxis
  rw [hr, hc, map_evalRingHom_eval]

end Papers.LowTotalDegree.FriedlSudanProof
