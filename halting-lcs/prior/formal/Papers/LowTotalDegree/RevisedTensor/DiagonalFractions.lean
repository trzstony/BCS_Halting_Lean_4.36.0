module

public import Papers.LowTotalDegree.RevisedTensor.Scalar
public import Papers.LowTotalDegree.RevisedTensor.MatrixFraction
import Mathlib.Tactic

/-! Diagonal forms of the fractions, after choosing the real spectral basis of the test
matrix on the auxiliary index space. The matrix outputs enter through squared norms. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Finset
open scoped ComplexOrder

/-- Reflecting the two input indices in the weighted diagonal score gives exactly one half. -/
theorem reflected_pair_score {I : Type*} [Fintype I] (d : I → ℝ)
    (hd : ∀ i, 0 < d i) (w : I → I → ℝ) (hw : ∀ i j, w i j = w j i) :
    (∑ i, ∑ j, d j / (d i + d j) * w i j) = (∑ i, ∑ j, w i j) / 2 := by
  have hflip : (∑ i, ∑ j, d j / (d i + d j) * w i j) =
      ∑ i, ∑ j, d i / (d i + d j) * w i j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hw j i, add_comm (d j) (d i)]
  have hadd : (∑ i, ∑ j, d j / (d i + d j) * w i j) +
      (∑ i, ∑ j, d i / (d i + d j) * w i j) = ∑ i, ∑ j, w i j := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← add_mul, ← add_div, add_comm (d j) (d i), div_self (add_pos (hd i) (hd j)).ne', one_mul]
  linarith

/-- The diagonal pairing identity of (M9) in the eigenbasis of the real auxiliary
test. The assumption here states the reflection of squared output amplitudes, before
specializing them to the covariance columns of the actual maximizing pair. -/
theorem diagonal_pair_payoff {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (d : I → ℝ) (hd : ∀ i, 0 < d i)
    (t : I × (I × O) → ℂ)
    (hreflect : ∀ i j, (∑ k, Complex.normSq (t (i, j, k))) =
      ∑ k, Complex.normSq (t (j, i, k))) :
    (⨆ z, quadraticPayoff
      (Matrix.diagonal fun i : I × (I × O) => ((1 + d i.1 / d i.2.1 : ℝ) : ℂ)) t z) =
      (∑ i, Complex.normSq (t i)) / 2 := by
  let e : I × (I × O) → ℝ := fun i => 1 + d i.1 / d i.2.1
  have he (i : I × (I × O)) : 0 < e i := by
    dsimp [e]
    have hp := div_pos (hd i.1) (hd i.2.1)
    linarith
  have hpd : (Matrix.diagonal fun i => (e i : ℂ)).PosDef := by
    refine Matrix.posDef_diagonal_iff.mpr fun i => ?_
    rw [Complex.pos_iff]
    simp [he i]
  change (⨆ z, quadraticPayoff (Matrix.diagonal fun i => (e i : ℂ)) t z) = _
  rw [payoff_sup_eq_inverse hpd]
  change inverseForm (Matrix.diagonal fun i => (e i : ℂ)) t = _
  rw [inverseForm_diagonal e (fun i => (he i).ne')]
  simp only [Fintype.sum_prod_type]
  have ht (i j : I) :
      (∑ k, Complex.normSq (t (i, j, k)) / e (i, j, k)) =
        d j / (d i + d j) * ∑ k, Complex.normSq (t (i, j, k)) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hp : d i + d j ≠ 0 := (add_pos (hd i) (hd j)).ne'
    have hden : e (i, j, k) = (d i + d j) / d j := by
      dsimp [e]
      field_simp [(hd j).ne']
      ring
    rw [hden]
    field_simp
  simp only [ht]
  exact reflected_pair_score d hd (fun i j => ∑ k, Complex.normSq (t (i, j, k))) hreflect

/-- The summed four-position scalar comparison (the first inequality of (M15)). -/
theorem four_position_score_le {I : Type*} [Fintype I] (d : I → ℝ)
    (hd : ∀ i, 0 < d i) (w : I → I → I → I → ℝ) (hw : ∀ i j k l, 0 ≤ w i j k l) :
    (∑ i, ∑ j, ∑ k, ∑ l, d j / (d i + d j) * (d k / (d k + d l)) * w i j k l) ≤
    ∑ i, ∑ j, ∑ k, ∑ l,
      (d j / (d i + d j + d k) + d k / (d j + d k + d l)) * w i j k l := by
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (four_fraction_scalar (hd i) (hd j) (hd k) (hd l)) (hw i j k l)

end Papers.LowTotalDegree.RevisedTensor
