/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Algebra.Polynomial.Bivariate
import CslibFrontier.Foundations.Algebra.Polynomial.BivariateSwap
import Papers.LowTotalDegree.FSBackportDegree
import Papers.LowTotalDegree.FSBackportSudanInterpolant
import Papers.LowTotalDegree.FSBackportBivariateResultant
import Mathlib.LinearAlgebra.Lagrange

public section

namespace Cslib.PCP

open Polynomial Code Module
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F]

theorem degree_eval_C_lt_of_coeff_degree_lt (Q : F[X][Y]) (y : F) {d : ℕ}
    (hcoeff : ∀ i, (Q.coeff i).degree < d) : (Q.eval (C y)).degree < d := by
  rw [eval_eq_sum, Polynomial.sum]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun i _ => ?_)
  have := hcoeff i
  compute_degree!

/-- A table on a product set whose rows and columns are Reed–Solomon codewords is the
evaluation of one polynomial with both degree cutoffs. Interpolate from a set of `a`
columns, each represented by a polynomial of degree below `b`. -/
theorem exists_bivariate_of_reedSolomon_rows_columns (A B : Finset F) (a b : ℕ)
    (ha : a ≤ A.card) (table : F → F → F)
    (hrow : ∀ y : B, (fun x : A => table x y) ∈ reedSolomon Subtype.val a)
    (hcol : ∀ x : A, (fun y : B => table x y) ∈ reedSolomon Subtype.val b) :
    ∃ Q : F[X][Y], (∀ i, (Q.coeff i).degree < ↑a) ∧ Q.degree < ↑b ∧
      ∀ x ∈ A, ∀ y ∈ B, Q.evalEval x y = table x y := by
  classical
  obtain ⟨S, hSA, hcard⟩ := Finset.exists_subset_card_eq ha
  have hid : Set.InjOn (id : F → F) S := fun _ _ _ _ h => h
  choose col hcolDegree hcolEval using fun x => mem_reedSolomon.mp (hcol x)
  let P (x : F) : F[X] := if hx : x ∈ A then col ⟨x, hx⟩ else 0
  let Q : F[X][Y] := ∑ x ∈ S, C (Lagrange.basis S id x) * (P x).map C
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_map, Nat.cast_withBot]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe a)).2 ?_)
    intro x hx
    rw [← hcard]
    compute_degree
    rw [Lagrange.degree_basis hid hx]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (Finset.card_pos.mpr ⟨x, hx⟩) Nat.zero_lt_one)
  · unfold Q
    rw [Nat.cast_withBot]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe b)).2 ?_)
    intro x hx
    compute_degree
    simpa only [P, dite_eq_left (hSA hx), Nat.cast_withBot] using hcolDegree ⟨x, hSA hx⟩
  · intro x hx y hy
    obtain ⟨row, hdegree, heval⟩ := mem_reedSolomon.mp (hrow ⟨y, hy⟩)
    have hrowEq : row = Lagrange.interpolate S id (fun i => (P i).eval y) := by
      apply Lagrange.eq_interpolate_of_eval_eq _ hid (hcard.symm ▸ hdegree)
      intro i hi
      rw [show P i = col ⟨i, hSA hi⟩ from dite_eq_left (hSA hi)]
      exact (congrFun heval ⟨i, hSA hi⟩).trans (congrFun (hcolEval ⟨i, hSA hi⟩) ⟨y, hy⟩).symm
    have hQrow : Q.eval (C y) = row := by
      rw [hrowEq, Lagrange.interpolate_apply]
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_map_apply, mul_comm]
    rw [evalEval, hQrow]
    exact congrFun heval ⟨x, hx⟩

/-- When the grid disagreements are fewer than `eX * eY`, a nonzero locator `E` with
those degree cutoffs makes the multiplied row and column polynomials agree. If the
grid has enough points for the resulting degree bounds, all those products are
the restrictions of one bivariate polynomial `N`. This is the interpolation step
toward the common-grid proximity bound of [BenSassonSudan2008], §6.6. -/
theorem exists_bivariate_locator_mul_slices [DecidableEq F] (A B : Finset F) (rows cols : F → F[X])
    {a b eX eY : ℕ} (hrow : ∀ y ∈ B, (rows y).degree < a)
    (hcol : ∀ x ∈ A, (cols x).degree < b)
    (ha : eX + a ≤ A.card) (hb : eY + b ≤ B.card)
    (hbad : ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2).card < eX * eY) :
    ∃ E N : F[X][Y], E ≠ 0 ∧ (∀ j, (E.coeff j).degree < eX) ∧ E.degree < eY ∧
      (∀ j, (N.coeff j).degree < ↑(eX + a)) ∧ N.degree < ↑(eY + b) ∧
      (∀ y ∈ B, N.eval (C y) = E.eval (C y) * rows y) ∧
      (∀ x ∈ A, N.map (evalRingHom x) = E.map (evalRingHom x) * cols x) := by
  obtain ⟨E, hE, hEX, hEY, hzero⟩ :=
    Polynomial.Bivariate.exists_ne_zero_evalEval_eq_zero_of_card_lt _ hbad
  let row (y : F) := E.eval (C y) * rows y
  let col (x : F) := E.map (evalRingHom x) * cols x
  have hrowDeg (y : F) (hy : y ∈ B) : (row y).degree < ↑(eX + a) :=
    degree_mul_lt_add_of_lt_of_le (degree_eval_C_lt_of_coeff_degree_lt E y hEX) (hrow y hy).le
  have hcolDeg (x : F) (hx : x ∈ A) : (col x).degree < ↑(eY + b) :=
    degree_mul_lt_add_of_lt_of_le (degree_map_le.trans_lt hEY) (hcol x hx).le
  have hagree (x : F) (hx : x ∈ A) (y : F) (hy : y ∈ B) : (row y).eval x = (col x).eval y := by
    unfold row col
    rw [eval_mul, eval_mul, map_evalRingHom_eval]
    change E.evalEval x y * (rows y).eval x = E.evalEval x y * (cols x).eval y
    by_cases heq : (rows y).eval x = (cols x).eval y
    · rw [heq]
    · have hz := hzero (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, heq⟩)
      rw [hz, zero_mul, zero_mul]
  obtain ⟨N, hNX, hNY, hN⟩ := exists_bivariate_of_reedSolomon_rows_columns A B _ _ ha
    (fun x y => (row y).eval x)
    (fun y => eval_mem_reedSolomon Subtype.val (hrowDeg y y.property))
    (fun x => mem_reedSolomon.mpr ⟨col x, hcolDeg x x.property,
      funext fun y => (hagree x x.property y y.property).symm⟩)
  refine ⟨E, N, hE, hEX, hEY, hNX, hNY, ?_, ?_⟩
  · intro y hy
    exact eq_of_degrees_lt_of_eval_finset_eq A
      ((degree_eval_C_lt_of_coeff_degree_lt N y hNX).trans_le (Nat.cast_le.mpr ha))
      ((hrowDeg y hy).trans_le (Nat.cast_le.mpr ha)) (fun x hx => hN x hx y hy)
  · intro x hx
    apply eq_of_degrees_lt_of_eval_finset_eq B
      (degree_map_le.trans_lt (hNY.trans_le (Nat.cast_le.mpr hb)))
      ((hcolDeg x hx).trans_le (Nat.cast_le.mpr hb))
    intro y hy
    rw [map_evalRingHom_eval, hN x hx y hy]
    exact hagree x hx y hy

/-- If the row and column fits disagree at fewer than `eX * eY` grid points, the
same bivariate polynomial fits all but at most `eY - 1` rows and `eX - 1` columns,
provided the two interpolant degree bounds divided by the corresponding grid sizes
sum to less than one. The degree cutoffs `a` and `b` are positive. This is a slice
agreement step toward the product-set proximity estimate in [BenSassonSudan2008], §6.6. -/
theorem exists_bivariate_agree_on_grid_slices [DecidableEq F] (A B : Finset F)
    (rows cols : F → F[X])
    {a b eX eY : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hrow : ∀ y ∈ B, (rows y).degree < a) (hcol : ∀ x ∈ A, (cols x).degree < b)
    (hsize : (eX + a - 1) * B.card + (eY + b - 1) * A.card < A.card * B.card)
    (hbad : ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2).card < eX * eY) :
    ∃ Q : F[X][Y], (∀ j, (Q.coeff j).degree < a) ∧ Q.degree < b ∧
      B.card - (eY - 1) ≤ (B.filter fun y => Q.eval (C y) = rows y).card ∧
      A.card - (eX - 1) ≤ (A.filter fun x => Q.map (evalRingHom x) = cols x).card := by
  have hA : eX + a ≤ A.card := by
    have := Nat.lt_of_mul_lt_mul_right ((Nat.le_add_right _ _).trans_lt hsize)
    omega
  have hB : eY + b ≤ B.card := by
    have h := (Nat.le_add_left _ _).trans_lt hsize
    rw [Nat.mul_comm (eY + b - 1)] at h
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  obtain ⟨E, N, hE, hEX, hEY, hNX, hNY, hNrow, hNcol⟩ :=
    exists_bivariate_locator_mul_slices A B rows cols hrow hcol hA hB hbad
  have hEdegX := (Bivariate.natDegree_swap_le_iff E _).2 fun j =>
    natDegree_le_pred_of_degree_lt (hEX j)
  have hEdegY := natDegree_le_pred_of_degree_lt hEY
  obtain ⟨Q, _, hQX, hQY, hQcol, hQrow⟩ := Bivariate.exists_quotient_of_slice_mul
    (rX := a - 1) (rY := b - 1) A B hE
    ((Bivariate.natDegree_swap_le_iff N _).2 fun j => natDegree_le_pred_of_degree_lt (hNX j))
    (natDegree_le_pred_of_degree_lt hNY) hsize (by omega) (by omega)
    (fun x hx => ⟨natDegree_le_pred_of_degree_lt (hcol x hx), hNcol x hx⟩)
    (fun y hy => ⟨natDegree_le_pred_of_degree_lt (hrow y hy), hNrow y hy⟩)
  refine ⟨Q, fun j => degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_),
    degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)), ?_, ?_⟩
  · have := (Bivariate.natDegree_swap_le_iff Q _).1 hQX j
    omega
  · have hcount : B.card - E.natDegree ≤ (B.filter fun y => E.eval (C y) ≠ 0).card := by
      simpa only [Bivariate.swap_swap_apply, ← Bivariate.eval_C_eq_map_swap] using
        Bivariate.card_sub_natDegree_swap_le_filter_map_ne_zero B
          ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).2 hE)
    exact (Nat.sub_le_sub_left hEdegY _).trans (hcount.trans
      (Finset.card_le_card (Finset.monotone_filter_right B hQrow)))
  · exact (Nat.sub_le_sub_left hEdegX _).trans
      ((Bivariate.card_sub_natDegree_swap_le_filter_map_ne_zero A hE).trans
        (Finset.card_le_card (Finset.monotone_filter_right A hQcol)))


end Cslib.PCP
