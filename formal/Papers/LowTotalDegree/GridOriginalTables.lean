module

public import Papers.LowTotalDegree.GridCompletedTables
public import Papers.LowTotalDegree.RevisedTensor.RectangularSupport
public import Papers.LowTotalDegree.BCSHalting.EnsembleDefect
import Mathlib.Tactic

/-! Realize and extend the grid's completed table ensemble. The extension
preserves the rectangular strategy's bilateral moments exactly. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators ComplexOrder MatrixOrder

variable {Q A N H R : Type} [Fintype Q] [Fintype A] [Fintype N] [Fintype H] [Fintype R]

omit [Fintype H] in
open scoped Classical in
/-- Evaluation loss of one table POVM. The effects on the right are in
the coefficient-matrix (transposed Bob) convention throughout. -/
noncomputable def gridEvalCost (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (Z : Matrix N R ℂ) (P : (Q → A) → Matrix R R ℂ) : ℝ :=
  ∑ q, p q * ((Zᴴ * Z).trace.re - ∑ f, (Zᴴ * M q (f q) * Z * P f).trace.re)

omit [Fintype H] [Fintype R] in
open scoped Classical in
theorem grid_realize_table_cost [Nonempty A]
    (p : Q → ℝ) (hp₁ : ∑ x, p x = 1) (M : Q → A → Matrix N N ℂ)
    {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (T : (Q → A) → Matrix N N ℂ) (hT : Ensemble (X * X) T) :
    ∃ P : (Q → A) → Matrix N N ℂ, Comparison.IsPOVM P ∧
      gridEvalCost p M X P = ∑ f, (abstainingCosts p M (some f) * T f).trace.re := by
  obtain ⟨P, hP, h⟩ := realize_ensemble T hT.1
  rw [hT.2, CFC.sqrt_mul_self _ hX.nonneg] at h
  refine ⟨P, hP, ?_⟩
  have ht (q : Q) (f : Q → A) :
      (X * M q (f q) * X * P f).trace = (M q (f q) * T f).trace := by
    rw [show X * M q (f q) * X * P f = X * (M q (f q) * X * P f)
        by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm X]
    rw [show M q (f q) * X * P f * X = M q (f q) * (X * P f * X)
      by simp only [Matrix.mul_assoc], h f]
  have hh : (X * X).trace.re = ∑ f, (T f).trace.re := by
    rw [← hT.2, Matrix.trace_sum, Complex.re_sum]
  simp only [gridEvalCost, hX.isHermitian.eq, ht, abstainingCosts, Matrix.sub_mul,
    Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib, mul_sub,
    ← Finset.sum_mul, hp₁, one_mul, hh, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]
  rw [sum_comm]
  simp only [Finset.mul_sum]

open scoped Classical in
/-- A table found on the Schmidt support gives one POVM on the original
right space, not on a dilation. Its randomized score is identical for
the unchanged rectangular coefficient matrix. -/
theorem grid_extend_table_rectangular [Nonempty A]
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (V : Matrix N H ℂ) (hV : Vᴴ * V = 1)
    (J : Matrix R H ℂ) (hJ : Jᴴ * J = 1)
    {X : Matrix H H ℂ} (hX : X.IsHermitian) {Z : Matrix N R ℂ} (hZ : Z = V * X * Jᴴ)
    (P : (Q → A) → Matrix H H ℂ) (hP : Comparison.IsPOVM P) :
    ∃ T : (Q → A) → Matrix R R ℂ, Comparison.IsPOVM T ∧
      gridEvalCost p M Z T =
        gridEvalCost p (fun q a => Vᴴ * M q a * V) X P := by
  let f₀ : Q → A := fun _ => Classical.choice (inferInstance : Nonempty A)
  let T := extendSupport J P f₀
  have ht (f : Q → A) : Jᴴ * T f * J = P f := extendSupport_compress J hJ P f₀ f
  refine ⟨T, extendSupport_isPOVM J hJ P hP f₀, ?_⟩
  have hm (q : Q) (f : Q → A) :
      (Zᴴ * M q (f q) * Z * T f).trace =
        (X * (Vᴴ * M q (f q) * V) * X * P f).trace := by
    rw [hZ, rectangular_compress_moment V X J hX, ht]
  have hn : (Zᴴ * Z).trace = (X * X).trace := by
    have h := rectangular_compress_moment V X J hX (1 : Matrix N N ℂ) (1 : Matrix R R ℂ)
    simpa only [← hZ, Matrix.mul_one, Matrix.one_mul, hV, hJ] using h
  simp only [gridEvalCost, hm, hn, hX.eq]

end Papers.LowTotalDegree.Grid
