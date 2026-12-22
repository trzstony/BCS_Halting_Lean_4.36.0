module

public import Papers.LowTotalDegree.BCSHalting.VectorDeviation
public import Papers.LowTotalDegree.BCSHalting.OptimalLabels
import Mathlib.Tactic

/-! Split the optimum's table parts into exactly their nonzero columns. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N Q A : Type*} [Fintype N] [Fintype Q] [Fintype A] [DecidableEq N]

abbrev NonzeroTableColumn (Z : (Q → A) → Matrix N N ℂ) :=
  {j : (Q → A) × N // matrixColumn (Z j.1) j.2 ≠ 0}

omit [Fintype Q] [Fintype A] [DecidableEq N] in
theorem realForm_one_eq_vectorSquare [DecidableEq N] (u : N → ℂ) :
    realForm (1 : Matrix N N ℂ) u u = vectorSquare u := by
  simp only [realForm, Matrix.one_mulVec, dotProduct, Pi.star_apply,
    Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, vectorSquare]

open scoped Classical in
omit [DecidableEq N] in
theorem normalized_table_columns
    (ρ : Matrix N N ℂ) (W : Option (Q → A) → Matrix N N ℂ)
    (hW : Ensemble ρ W) (Z : (Q → A) → Matrix N N ℂ)
    (hZ : ∀ f, (Z f).PosSemidef) (hZW : ∀ f, Z f * Z f = W (some f))
    (C : (Q → A) → Matrix N N ℂ) :
    ∃ u : NonzeroTableColumn Z → N → ℂ,
      (∀ j, vectorSquare (u j) = 1) ∧
      (∀ j, ∃ a, Z j.1.1 *ᵥ a = u j) ∧
      (∀ j, ((vectorSquare (matrixColumn (Z j.1.1) j.1.2) : ℝ) : ℂ) •
        columnOuter (u j) (u j) =
          columnOuter (matrixColumn (Z j.1.1) j.1.2) (matrixColumn (Z j.1.1) j.1.2)) ∧
      (∑ j, ((vectorSquare (matrixColumn (Z j.1.1) j.1.2) : ℝ) : ℂ) •
        columnOuter (u j) (u j)) = ρ - W none ∧
      (∑ j, vectorSquare (matrixColumn (Z j.1.1) j.1.2) * realForm (C j.1.1) (u j) (u j)) =
        ∑ f, (C f * W (some f)).trace.re := by
  choose u hunit hr hout using
    (fun j : NonzeroTableColumn Z => normalized_column (Z j.1.1) j.1.2 j.2)
  refine ⟨u, hunit, hr, hout, ?_, ?_⟩
  · simp only [hout]
    rw [← Finset.subtype_univ (fun j : (Q → A) × N => matrixColumn (Z j.1) j.2 ≠ 0),
      Finset.sum_subtype_eq_sum_filter (fun j : (Q → A) × N =>
        columnOuter (matrixColumn (Z j.1) j.2) (matrixColumn (Z j.1) j.2)),
      Finset.sum_filter]
    have hz (j : (Q → A) × N) :
        (if matrixColumn (Z j.1) j.2 ≠ 0 then
          columnOuter (matrixColumn (Z j.1) j.2) (matrixColumn (Z j.1) j.2) else 0) =
        columnOuter (matrixColumn (Z j.1) j.2) (matrixColumn (Z j.1) j.2) := by
      split_ifs with h
      · rfl
      · push Not at h
        simp [h, columnOuter, Matrix.vecMulVec]
        rfl
    simp only [hz, Fintype.sum_prod_type, columnOuter_sum, (hZ _).isHermitian.eq, hZW]
    have hh := hW.2
    rw [Fintype.sum_option] at hh
    rw [← hh, add_comm (W none), add_sub_cancel_right]
  · have he (j : NonzeroTableColumn Z) :
        vectorSquare (matrixColumn (Z j.1.1) j.1.2) * realForm (C j.1.1) (u j) (u j) =
          realForm (C j.1.1) (matrixColumn (Z j.1.1) j.1.2) (matrixColumn (Z j.1.1) j.1.2) := by
      have heq := congrArg (fun D => (C j.1.1 * D).trace.re) (hout j)
      simpa only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        trace_column_outer, realForm] using heq
    simp only [he]
    rw [← Finset.subtype_univ (fun j : (Q → A) × N => matrixColumn (Z j.1) j.2 ≠ 0),
      Finset.sum_subtype_eq_sum_filter (fun j : (Q → A) × N =>
        realForm (C j.1) (matrixColumn (Z j.1) j.2) (matrixColumn (Z j.1) j.2)),
      Finset.sum_filter]
    have hz (j : (Q → A) × N) :
        (if matrixColumn (Z j.1) j.2 ≠ 0 then
          realForm (C j.1) (matrixColumn (Z j.1) j.2) (matrixColumn (Z j.1) j.2) else 0) =
        realForm (C j.1) (matrixColumn (Z j.1) j.2) (matrixColumn (Z j.1) j.2) := by
      split_ifs with h
      · rfl
      · push Not at h
        simp [h, realForm]
    simp only [hz, Fintype.sum_prod_type]
    refine sum_congr rfl fun f _ => ?_
    have hroot : Z f * (Z f)ᴴ = W (some f) := by rw [(hZ f).isHermitian.eq, hZW]
    rw [← hroot, ← columnOuter_sum,
      Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    simp only [trace_column_outer, realForm]

open scoped Classical in
/-- The optimal objective supplies simultaneously the vector weights,
the original-table labels, and the exact first error moment. -/
theorem optimal_normalized_table_columns
    (ρ : Matrix N N ℂ) (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (W : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble ρ W)
    (hmin : ∀ V, Ensemble ρ V → ensembleCost (abstainingCosts p M) W ≤
      ensembleCost (abstainingCosts p M) V)
    (Z : (Q → A) → Matrix N N ℂ)
    (hZ : ∀ f, (Z f).PosSemidef) (hZW : ∀ f, Z f * Z f = W (some f)) :
    ∃ u : NonzeroTableColumn Z → N → ℂ,
      let w := fun j : NonzeroTableColumn Z => vectorSquare (matrixColumn (Z j.1.1) j.1.2)
      let t := fun j : NonzeroTableColumn Z =>
        1 - ∑ x, p x * realForm (M x (j.1.1 x)) (u j) (u j)
      (∀ j, 0 < w j ∧ vectorSquare (u j) = 1) ∧
      (∀ j x, 0 < p x → ∀ a, realForm (M x a) (u j) (u j) ≤
        realForm (M x (j.1.1 x)) (u j) (u j)) ∧
      (∀ j, t j ≤ 1 / 8) ∧
      (∀ j, ((vectorSquare (matrixColumn (Z j.1.1) j.1.2) : ℝ) : ℂ) •
        columnOuter (u j) (u j) =
          columnOuter (matrixColumn (Z j.1.1) j.1.2) (matrixColumn (Z j.1.1) j.1.2)) ∧
      (∑ j, (w j : ℂ) • columnOuter (u j) (u j)) = ρ - W none ∧
      (ρ - ∑ j, (w j : ℂ) • columnOuter (u j) (u j)).PosSemidef ∧
      (∑ j, w j * t j) = ∑ f, (abstainingCosts p M (some f) * W (some f)).trace.re := by
  obtain ⟨u, hunit, hr, hout, hs, hc⟩ := normalized_table_columns ρ W hW Z hZ hZW
    (fun f => abstainingCosts p M (some f))
  refine ⟨u, fun j => ⟨vectorSquare_pos j.2, hunit j⟩, ?_, ?_, hout, hs, ?_, ?_⟩
  · intro j x hx a
    exact optimal_table_point_maximum ρ p M W hW hmin j.1.1 (Z j.1.1)
      (hZ j.1.1) (hZW j.1.1) (u j) (hr j) x hx a
  · intro j
    have hu : realForm (1 : Matrix N N ℂ) (u j) (u j) = 1 := by
      rw [realForm_one_eq_vectorSquare, hunit j]
    exact optimal_table_mean_error ρ p M W hW hmin j.1.1 (Z j.1.1)
      (hZ j.1.1) (hZW j.1.1) (u j) (hr j) hu
  · dsimp only
    rw [hs, sub_sub_cancel]
    exact hW.1 none
  · convert hc using 1
    refine sum_congr rfl fun j _ => ?_
    rw [abstainingCost_table_realForm, realForm_one_eq_vectorSquare, hunit j]

end Papers.LowTotalDegree.BCSHalting
