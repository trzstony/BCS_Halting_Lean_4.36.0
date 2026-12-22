module

public import Papers.LowTotalDegree.GridRSBivariate
import Mathlib.Tactic

/-! The exact square-grid base case for Reed–Solomon tensor robustness. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function Polynomial Polynomial.Bivariate
open scoped Polynomial.Bivariate BigOperators

variable {K : Type} [Field K]

omit [Field K] in
private theorem grid_dist_triangle {X : Type} [Fintype X] (f g h : X → K) :
    distance f h ≤ distance f g + distance g h := by
  unfold distance
  rw [← expect_add_distrib]
  exact expect_le_expect fun x _ => mismatch_triangle _ _ _

omit [Field K] in
private theorem grid_dist_symm {X : Type} [Fintype X] (f g : X → K) :
    distance f g = distance g f := by
  exact expect_congr rfl fun x _ => by
    classical
    by_cases he : f x = g x
    · simp [he]
    · exact (mismatch_of_ne he).trans (mismatch_of_ne (Ne.symm he)).symm

omit [Field K] in
private theorem grid_dist_one {X : Type} [Fintype X] [Nonempty X] (f g : X → K) :
    distance f g ≤ 1 := by
  rw [← Fintype.expect_const (ι := X) (1 : ℝ)]
  exact expect_le_expect fun x _ => mismatch_le_one _ _

private theorem grid_deg_le {p : K[X]} {r : ℕ} (h : p.degree < (↑(r + 1) : WithBot ℕ)) :
    p.natDegree ≤ r := by
  by_cases hz : p = 0
  · simp [hz]
  · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).2 h)

set_option maxHeartbeats 600000 in
-- Choose best rows and columns, and apply the proved integer agreement bound.
open scoped Classical in
theorem grid_rs_robust_product (J : Finset K) (hJ : J.Nonempty) (r : ℕ)
    (hr : 128 * r ≤ J.card)
    (C : Finset (J → K)) (hC : C.Nonempty)
    (hCeq : ∀ g, g ∈ C ↔ g ∈ Cslib.Code.reedSolomon Subtype.val (r + 1))
    (f : J × J → K) :
    ∃ h : J × J → K, (∀ y, (fun x => h (x,y)) ∈ C) ∧ (∀ x, (fun y => h (x,y)) ∈ C) ∧
      distance h f ≤ 32 * (((𝔼 y : J, localCodeDistance C hC (fun x => f (x,y))) +
        (𝔼 x : J, localCodeDistance C hC (fun y => f (x,y)))) / 2) := by
  let : Nonempty J := hJ.to_subtype
  let uR := 𝔼 y : J, localCodeDistance C hC (fun x => f (x,y))
  let uC := 𝔼 x : J, localCodeDistance C hC (fun y => f (x,y))
  let u := (uR + uC) / 2
  by_cases hlarge : 1 / 32 ≤ u
  · obtain ⟨g, hg⟩ := hC
    let H (_ : J × J) := (0 : K)
    have hz : (0 : J → K) ∈ C :=
      (hCeq _).2 ((Cslib.Code.reedSolomon Subtype.val (r + 1)).zero_mem)
    have hu : 1 ≤ 32 * u := by linarith only [hlarge]
    exact ⟨H, fun _ => hz, fun _ => hz, (grid_dist_one H f).trans hu⟩
  have hR (y : J) : ∃ w ∈ C,
      localCodeDistance C hC (fun x => f (x,y)) = distance (fun x => f (x,y)) w :=
    Finset.exists_mem_eq_inf' hC _
  have hC₁ (x : J) : ∃ w ∈ C,
      localCodeDistance C hC (fun y => f (x,y)) = distance (fun y => f (x,y)) w :=
    Finset.exists_mem_eq_inf' hC _
  choose R hRC hRD using hR
  choose U hUC hUD using hC₁
  have hRP (y : J) : ∃ p : K[X], p.degree < (↑(r + 1) : WithBot ℕ) ∧
      (fun x : J => p.eval x.val) = R y :=
    Cslib.Code.mem_reedSolomon.mp ((hCeq _).1 (hRC y))
  have hUP (x : J) : ∃ p : K[X], p.degree < (↑(r + 1) : WithBot ℕ) ∧
      (fun y : J => p.eval y.val) = U x :=
    Cslib.Code.mem_reedSolomon.mp ((hCeq _).1 (hUC x))
  choose RP hRPd hRPval using hRP
  choose UP hUPd hUPval using hUP
  let row (y : K) := if hy : y ∈ J then RP ⟨y, hy⟩ else 0
  let col (x : K) := if hx : x ∈ J then UP ⟨x, hx⟩ else 0
  let FR (p : J × J) := (row p.2.val).eval p.1.val
  let FC (p : J × J) := (col p.1.val).eval p.2.val
  have hFR (p : J × J) : FR p = R p.2 p.1 := by
    simpa only [FR, row, dite_eq_left p.2.property] using congrFun (hRPval p.2) p.1
  have hFC (p : J × J) : FC p = U p.1 p.2 := by
    simpa only [FC, col, dite_eq_left p.1.property] using congrFun (hUPval p.1) p.2
  have hdR : distance f FR = uR := by
    unfold distance uR
    rw [Fintype.expect_prod_type, expect_comm]
    refine expect_congr rfl fun y _ => ?_
    rw [hRD]
    exact expect_congr rfl fun x _ => by rw [hFR]
  have hdC : distance f FC = uC := by
    unfold distance uC
    rw [Fintype.expect_prod_type]
    refine expect_congr rfl fun x _ => ?_
    rw [hUD]
    exact expect_congr rfl fun y _ => by rw [hFC]
  have hdis : distance FR FC ≤ 2 * u := by
    have h := grid_dist_triangle FR f FC
    rw [grid_dist_symm FR f, hdR, hdC] at h
    dsimp [u]
    linarith
  have huR : 0 ≤ uR := by
    rw [← hdR]
    exact expect_nonneg fun p _ => mismatch_nonneg _ _
  have huC : 0 ≤ uC := by
    rw [← hdC]
    exact expect_nonneg fun p _ => mismatch_nonneg _ _
  have hlow : distance FR FC < 1 / 16 := by linarith
  have hRdeg (y : K) (hy : y ∈ J) : (row y).natDegree ≤ r := by
    simpa only [row, dite_eq_left hy] using grid_deg_le (hRPd ⟨y,hy⟩)
  have hCdeg (x : K) (hx : x ∈ J) : (col x).natDegree ≤ r := by
    simpa only [col, dite_eq_left hx] using grid_deg_le (hUPd ⟨x,hx⟩)
  obtain ⟨Q, hQX, hQY, hQ⟩ := grid_ps_square_row_distance J hJ r hr row col hRdeg hCdeg hlow
  let H (p : J × J) := Q.evalEval p.1.val p.2.val
  refine ⟨H, fun y => (hCeq _).2 (grid_bivariate_eval_row J r Q hQX y),
    fun x => (hCeq _).2 (grid_bivariate_eval_col J r Q hQY x), ?_⟩
  have hv := grid_dist_triangle H FR f
  rw [grid_dist_symm FR f, hdR] at hv
  change distance H FR ≤ 2 * distance FR FC at hQ
  change distance H f ≤ 32 * u
  dsimp [u] at hdis ⊢
  linarith

end Papers.LowTotalDegree.Grid
