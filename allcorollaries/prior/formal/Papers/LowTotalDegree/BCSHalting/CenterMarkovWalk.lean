module
public import Papers.LowTotalDegree.BCSHalting.CenterSignRounding
public import Papers.LowTotalDegree.BCSHalting.WeightedMarkovLazy
import Mathlib.Tactic

/-! Exact finite matrix implementation of the compressed reversible
lazy walk on the center atoms. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CenterMarkovWalk
open Matrix Finset CenterSignRounding PolarCornerError
open scoped BigOperators Matrix.Norms.Frobenius
variable {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
variable (A : Atoms J n)

noncomputable def overlap (U : unitary (Matrix n n ℂ)) (i j : J) : ℝ :=
  (Matrix.trace (A.p i * (U : Matrix n n ℂ) * A.p j * star (U : Matrix n n ℂ))).re

theorem overlap_star (U : unitary (Matrix n n ℂ)) (i j : J) :
    overlap A (star U) i j = overlap A U j i := by
  unfold overlap
  rw [Unitary.coe_star, star_star]
  congr 1
  simpa only [Matrix.mul_assoc] using
    (Matrix.trace_mul_comm (A.p i * star (U : Matrix n n ℂ))
      (A.p j * (U : Matrix n n ℂ)))

theorem overlap_nonneg (U : unitary (Matrix n n ℂ)) (i j : J) :
    0 ≤ overlap A U i j := by
  let V : Matrix n n ℂ := U
  let B : Matrix n n ℂ := A.p i * V * A.p j
  have hgram : star B * B = A.p j * star V * A.p i * V * A.p j := by
    have hp (k : J) : star (A.p k) = A.p k := A.hermitian k
    simp only [B, star_mul, hp]
    calc
      _ = A.p j * star V * (A.p i * A.p i) * V * A.p j := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [p_sq]
  have htr : (star B * B).trace =
      (A.p i * V * A.p j * star V).trace := by
    rw [hgram]
    calc
      _ = (A.p j * (A.p j * star V * A.p i * V)).trace := Matrix.trace_mul_comm _ _
      _ = (A.p j * star V * A.p i * V).trace := by rw [← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, p_sq]
      _ = _ := by
        simpa only [Matrix.mul_assoc] using
          Matrix.trace_mul_comm (A.p j * star V) (A.p i * V)
  have hh : ‖B‖ ^ 2 = overlap A U i j := by
    rw [norm_sq_gram]
    change (star B * B).trace.re = _
    rw [htr]
    rfl
  rw [← hh]
  positivity

theorem overlap_rows (U : unitary (Matrix n n ℂ)) (i : J) :
    ∑ j, overlap A U i j = weight A i := by
  unfold overlap weight
  rw [← Complex.re_sum, ← Matrix.trace_sum]
  congr 2
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, A.sum, mul_one, Matrix.mul_assoc,
    show (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 from Unitary.coe_mul_star_self U,
    mul_one]

noncomputable def reversibleWeight {S : Type} [Fintype S]
    (U : S → unitary (Matrix n n ℂ)) (i j : J) : ℝ :=
  (𝔼 s, (overlap A (U s) i j + overlap A (star (U s)) i j) / 2)

theorem reversible_symm {S : Type} [Fintype S] (U : S → unitary (Matrix n n ℂ)) (i j : J) :
    reversibleWeight A U i j = reversibleWeight A U j i := by
  simp only [reversibleWeight, overlap_star]
  simp only [add_comm]

theorem reversible_nonneg {S : Type} [Fintype S] (U : S → unitary (Matrix n n ℂ)) (i j : J) :
    0 ≤ reversibleWeight A U i j :=
  Finset.expect_nonneg fun s _ => div_nonneg
    (add_nonneg (overlap_nonneg A _ _ _) (overlap_nonneg A _ _ _)) (by norm_num)

theorem reversible_rows {S : Type} [Fintype S] [Nonempty S]
    (U : S → unitary (Matrix n n ℂ)) (i : J) :
    ∑ j, reversibleWeight A U i j = weight A i := by
  unfold reversibleWeight
  rw [← Finset.expect_sum_comm]
  simp only [← Finset.sum_div, Finset.sum_add_distrib, overlap_rows]
  simp

theorem lazy_center_form_bounds {S : Type} [Fintype S] [Nonempty S]
    (U : S → unitary (Matrix n n ℂ)) (f : J → ℝ) :
    let w := WeightedMarkovLazy.lazyWeight (reversibleWeight A U) (weight A)
    0 ≤ (∑ i, ∑ j, w i j * f i * f j) ∧
      (∑ i, ∑ j, w i j * f i * f j) ≤ ∑ i, weight A i * (f i) ^ 2 :=
  WeightedMarkovLazy.lazy_form_bounds _ _ _ (reversible_nonneg A U) (weight_nonneg A)
    (reversible_symm A U) (reversible_rows A U)


theorem overlap_eval (U : unitary (Matrix n n ℂ)) (f : J → ℝ) (i : J) :
    (Matrix.trace (A.p i * (U : Matrix n n ℂ) * form A f * star (U : Matrix n n ℂ))).re =
      ∑ j, overlap A U i j * f j := by
  unfold form overlap
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, mul_smul_comm,
    smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem weight_mul_center_coeff (U : unitary (Matrix n n ℂ)) (f : J → ℝ) (i : J) :
    weight A i * coeff A ((U : Matrix n n ℂ) * form A f * star (U : Matrix n n ℂ)) i =
      ∑ j, overlap A U i j * f j := by
  rw [weighted_coeff, ← Matrix.mul_assoc, ← Matrix.mul_assoc, overlap_eval]

theorem lazy_weight_operator {S : Type} [Fintype S] [Nonempty S]
    (U : S → unitary (Matrix n n ℂ)) (f : J → ℝ) (i : J) :
    weight A i * (f i / 2 + (𝔼 s,
      (coeff A ((U s : Matrix n n ℂ) * form A f * star (U s : Matrix n n ℂ)) i +
        coeff A ((star (U s) : Matrix n n ℂ) * form A f *
          star (star (U s) : Matrix n n ℂ)) i) / 4)) =
      ∑ j, WeightedMarkovLazy.lazyWeight (reversibleWeight A U) (weight A) i j * f j := by
  have he (j : J) :
      WeightedMarkovLazy.lazyWeight (reversibleWeight A U) (weight A) i j * f j =
        (reversibleWeight A U i j * f j + if i = j then weight A i * f j else 0) / 2 := by
    by_cases he : i = j <;> simp only [WeightedMarkovLazy.lazyWeight, he, ite_true, ite_false]
      <;> ring
  simp_rw [he, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  have heval (s : S) :
      weight A i *
          ((coeff A ((U s : Matrix n n ℂ) * form A f * star (U s : Matrix n n ℂ)) i +
            coeff A ((star (U s) : Matrix n n ℂ) * form A f *
              star (star (U s) : Matrix n n ℂ)) i) / 4) =
        ((∑ j, overlap A (U s) i j * f j) +
          ∑ j, overlap A (star (U s)) i j * f j) / 4 := by
    rw [← mul_div_assoc, mul_add, weight_mul_center_coeff]
    rw [show weight A i * coeff A ((star (U s) : Matrix n n ℂ) * form A f *
        star (star (U s) : Matrix n n ℂ)) i =
          ∑ j, overlap A (star (U s)) i j * f j by
            simpa only [Unitary.coe_star] using weight_mul_center_coeff A (star (U s)) f i]
  have hs :
      (∑ j, reversibleWeight A U i j * f j) =
        𝔼 s, ((∑ j, overlap A (U s) i j * f j) +
          ∑ j, overlap A (star (U s)) i j * f j) / 2 := by
    unfold reversibleWeight
    simp_rw [Finset.expect_mul, ← Finset.expect_sum_comm, div_mul_eq_mul_div,
      ← Finset.sum_div, add_mul, Finset.sum_add_distrib]
  rw [mul_add, ← mul_div_assoc, Finset.mul_expect, hs, add_div, Finset.expect_div]
  simp_rw [heval, div_div]
  norm_num
  ring

end Papers.LowTotalDegree.BCSHalting.CenterMarkovWalk
