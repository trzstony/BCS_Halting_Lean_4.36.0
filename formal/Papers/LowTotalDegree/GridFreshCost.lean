module

public import Papers.LowTotalDegree.GridFreshReplacement
public import Papers.LowTotalDegree.BCSHalting.FreshFeasibility
import Mathlib.Tactic

/-! Exact objective of the grid's one-point filter before any error bounds. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators MatrixOrder ComplexOrder

variable {Q A N H B I : Type} [Fintype Q] [Fintype A] [Fintype N]
  [Fintype H] [Fintype B] [Fintype I]

open scoped Classical in
/-- The independent ordered-pair norm is exactly the returned ensemble
cost, after dropping its isometric pair lift and summing the opposite slot. -/
theorem grid_fresh_independent_cost
    (p : Q → ℝ) (hp₁ : ∑ x, p x = 1) (table : I → Q → A)
    (V : Q × Q → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : Q → I → Matrix N B ℂ) :
    gridFreshLoss p table (fun t i a => V t * CFC.sqrt (M t.1 a) * W t.2 i) =
      ∑ z, p z * ∑ i,
        (abstainingCosts p M (some (table i)) * (W z i * (W z i)ᴴ)).trace.re := by
  let D (z : Q) (i : I) := W z i * (W z i)ᴴ
  have hm (x : Q) (a : A) (Y : Matrix N B ℂ) :
      rectSquare (CFC.sqrt (M x a) * Y) = (M x a * (Y * Yᴴ)).trace.re := by
    have hh : (CFC.sqrt (M x a)).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
    rw [rectSquare, Matrix.conjTranspose_mul, hh.eq,
      Matrix.mul_assoc Yᴴ, ← Matrix.mul_assoc (CFC.sqrt (M x a)),
      CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg, Matrix.trace_mul_comm Yᴴ, Matrix.mul_assoc]
  have ha (z x i) :
      (∑ a, if a ≠ table i x then (M x a * D z i).trace.re else 0) =
        ((1 - M x (table i x)) * D z i).trace.re := by
    have hh := sum_filter_add_sum_filter_not univ (fun a => a ≠ table i x)
      (fun a => (M x a * D z i).trace.re)
    simp only [not_not, sum_filter, Finset.sum_ite_eq', mem_univ, ite_true,
      ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, (hM x).2] at hh
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    linarith only [hh]
  have hsum (z i) :
      (∑ x, p x * ((1 - M x (table i x)) * D z i).trace.re) =
        (abstainingCosts p M (some (table i)) * D z i).trace.re := by
    simp only [abstainingCosts, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hp₁, one_mul, Matrix.sum_mul,
      Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      Complex.re_sum, Complex.re_ofReal_mul]
  have hv (t : Q × Q) (i : I) (a : A) :
      rectSquare (V t * CFC.sqrt (M t.1 a) * W t.2 i) = (M t.1 a * D t.2 i).trace.re := by
    rw [Matrix.mul_assoc, rectSquare_isometry_left _ (hV t), hm]
  simp only [gridFreshLoss, hv, Fintype.sum_prod_type, ha]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_comm (p _) (p z), mul_assoc, ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => hsum z i

omit [Fintype H] in
open scoped Classical in
/-- The feasible ensemble returned by a fresh point uses the same
label on each retained column, so the previous objective applies. -/
theorem grid_fresh_returned_cost
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ) (table : I → Q → A)
    (C : Q → I → Matrix N B ℂ) (W' : Option (Q → A) → Matrix N N ℂ)
    (hret : ∀ f, W' (some f) = ∑ z, (p z : ℂ) •
      ∑ i ∈ univ.filter (fun i => table i = f), C z i * (C z i)ᴴ) :
    (∑ f, (abstainingCosts p M (some f) * W' (some f)).trace.re) =
      ∑ z, p z * ∑ i,
        (abstainingCosts p M (some (table i)) * (C z i * (C z i)ᴴ)).trace.re := by
  have htrace (z : Q) :
      (∑ f : Q → A, ∑ i ∈ univ.filter (fun i => table i = f),
        (abstainingCosts p M (some f) * (C z i * (C z i)ᴴ)).trace.re) =
      ∑ i, (abstainingCosts p M (some (table i)) * (C z i * (C z i)ᴴ)).trace.re := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (table i)]
    · simp
    · intro f _ hf; simp [Ne.symm hf]
    · simp
  simp only [hret, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by
    rw [← Finset.mul_sum]
    congr 1
    refine Eq.trans ?_ (htrace z)
    exact sum_congr rfl fun f _ => sum_congr (by ext i; simp) (fun _ _ => rfl)

end Papers.LowTotalDegree.Grid
