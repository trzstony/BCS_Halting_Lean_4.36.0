module

public import Papers.LowTotalDegree.GridRSPairBound
public import Papers.LowTotalDegree.GridDecode
import Mathlib.Tactic

/-! Interpretation of the integer Polishchuk–Spielman bound on a genuine
square evaluation grid. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Polynomial Polynomial.Bivariate
open scoped Polynomial.Bivariate BigOperators

variable {K : Type} [Field K]

omit [Field K] in
/-- The same nonzero-pair set counted as a finite typed product and as a
product of evaluation subsets. -/
theorem grid_card_restrict_prod (J : Finset K) (P : K × K → Prop) [DecidablePred P] :
    ((J ×ˢ J).filter P).card =
      (univ.filter (fun p : J × J => P (p.1.val, p.2.val))).card := by
  symm
  refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.property, p.2.property⟩, (mem_filter.mp hp).2⟩
  · intro p _ q _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · intro p hp
    obtain ⟨hp, hpP⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact ⟨(⟨p.1, ha⟩, ⟨p.2, hb⟩), mem_filter.mpr ⟨mem_univ _, hpP⟩, rfl⟩

omit [Field K] in
theorem grid_distance_count {X : Type} [Fintype X] [DecidableEq K] (f g : X → K) :
    distance f g = ((univ.filter (fun x => f x ≠ g x)).card : ℝ) / Fintype.card X := by
  rw [distance, Fintype.expect_eq_sum_div_card]
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = g x <;> simp [h, mismatch]

open scoped Classical in
theorem grid_square_distance_count [DecidableEq K] (J : Finset K) {row col : K → K[X]} :
    distance (fun p : J × J => (row p.2.val).eval p.1.val)
      (fun p : J × J => (col p.1.val).eval p.2.val) =
      ((rowColDisagree J J row col).card : ℝ) / (J.card : ℝ) ^ 2 := by
  rw [grid_distance_count, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, pow_two]
  congr 2
  rw [rowColDisagree, grid_card_restrict_prod]

/-- A bivariate witness gives a legal base-code row at every second coordinate. -/
theorem grid_bivariate_eval_row (J : Finset K) (r : ℕ) (Q : K[X][Y])
    (hX : (swap Q).natDegree ≤ r) (y : J) :
    (fun x : J => Q.evalEval x.val y.val) ∈ Cslib.Code.reedSolomon Subtype.val (r + 1) := by
  have hd : (Q.eval (C y.val)).natDegree ≤ r := by
    rw [eval_C_eq_map_swap]
    exact natDegree_map_le.trans hX
  refine Cslib.Code.mem_reedSolomon.mpr ⟨Q.eval (C y.val), ?_, rfl⟩
  exact (degree_le_of_natDegree_le hd).trans_lt (by exact_mod_cast Nat.lt_succ_self r)

/-- Its first-coordinate fibers are also legal base-code columns. -/
theorem grid_bivariate_eval_col (J : Finset K) (r : ℕ) (Q : K[X][Y])
    (hY : Q.natDegree ≤ r) (x : J) :
    (fun y : J => Q.evalEval x.val y.val) ∈ Cslib.Code.reedSolomon Subtype.val (r + 1) := by
  have hd : (Q.map (evalRingHom x.val)).natDegree ≤ r := natDegree_map_le.trans hY
  refine Cslib.Code.mem_reedSolomon.mpr ⟨Q.map (evalRingHom x.val), ?_, ?_⟩
  · exact (degree_le_of_natDegree_le hd).trans_lt (by exact_mod_cast Nat.lt_succ_self r)
  · exact funext fun y => map_evalRingHom_eval _ _ _

set_option maxHeartbeats 300000 in
-- Transport both mismatch sets to the actual finite square, with the joint constant two.
open scoped Classical in
theorem grid_ps_square_row_distance (J : Finset K) (hJ : J.Nonempty) (r : ℕ)
    (hdegree : 128 * r ≤ J.card)
    (row col : K → K[X])
    (hrow : ∀ y ∈ J, (row y).natDegree ≤ r)
    (hcol : ∀ x ∈ J, (col x).natDegree ≤ r)
    (herror : distance (fun p : J × J => (row p.2.val).eval p.1.val)
      (fun p : J × J => (col p.1.val).eval p.2.val) < 1 / 16) :
    ∃ Q : K[X][Y], (swap Q).natDegree ≤ r ∧ Q.natDegree ≤ r ∧
      distance (fun p : J × J => Q.evalEval p.1.val p.2.val)
          (fun p : J × J => (row p.2.val).eval p.1.val) ≤
        2 * distance (fun p : J × J => (row p.2.val).eval p.1.val)
          (fun p : J × J => (col p.1.val).eval p.2.val) := by
  have hJ₀ : 0 < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  rw [grid_square_distance_count] at herror
  have hE := (div_lt_iff₀ (by positivity : 0 < (J.card : ℝ) ^ 2)).1 herror
  have hEs : 16 * (rowColDisagree J J row col).card < J.card * J.card := by
    exact_mod_cast (show (16 : ℝ) * ((rowColDisagree J J row col).card : ℝ) <
      (J.card : ℝ) * J.card by nlinarith only [hE])
  obtain ⟨Q, hQX, hQY, hQ⟩ := grid_ps_square_count rfl rfl hdegree hrow hcol hEs
  refine ⟨Q, hQX, hQY, ?_⟩
  rw [grid_distance_count, grid_square_distance_count, Fintype.card_prod, Fintype.card_coe,
    Nat.cast_mul, pow_two, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hrowSub :
      (J ×ˢ J).filter (fun p => Q.evalEval p.1 p.2 ≠ (row p.2).eval p.1) ⊆
        (J ×ˢ J).filter (fun p =>
          (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1 ∨
          (Q.map (evalRingHom p.1)).eval p.2 ≠ (col p.1).eval p.2) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inl (mem_filter.mp hp).2⟩
  rw [← grid_card_restrict_prod J (fun p => Q.evalEval p.1 p.2 ≠ (row p.2).eval p.1)]
  exact_mod_cast (Finset.card_le_card hrowSub).trans hQ

end Papers.LowTotalDegree.Grid
