module

public import Papers.LowTotalDegree.RevisedTensor.RectPartialPrediction
public import CslibFrontier.Foundations.Quantum.POVM.Optimization
import Mathlib.Tactic

/-! Positive table operators and the exact separate-label dual bound. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

variable {Q A N H : Type*} [Fintype Q] [Fintype N] [Fintype H]

noncomputable def tableOperator (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (Z : Matrix N H ℂ) (g : Q → A) : Matrix H H ℂ :=
  ∑ x, (p x : ℂ) • (Zᴴ * M x (g x) * Z)

omit [Fintype H] in
theorem tableOperator_psd (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x a, (M x a).PosSemidef)
    (Z : Matrix N H ℂ) (g : Q → A) :
    (tableOperator p M Z g).PosSemidef := by
  unfold tableOperator
  refine Matrix.posSemidef_sum _ fun x _ => ?_
  change (p x • (Zᴴ * M x (g x) * Z)).PosSemidef
  exact ((hM x _).conjTranspose_mul_mul_same Z).smul (hp x)

theorem tableOperator_moment (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (Z : Matrix N H ℂ) (g : Q → A) (R : Matrix H H ℂ) :
    ((R * tableOperator p M Z g).trace).re = rectTableScore p M Z g R := by
  rw [Matrix.trace_mul_comm R]
  simp only [tableOperator, rectTableScore, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

variable {I H' I' : Type*} [Fintype I] [Fintype H'] [Fintype I']

theorem table_optimal_certificate [DecidableEq H] [Nonempty I]
    (D : I → Matrix H H ℂ) (hD : ∀ i, (D i).PosSemidef) :
    ∃ (T : I → Matrix H H ℂ) (Y : Matrix H H ℂ),
      Comparison.IsPOVM T ∧ Y.PosSemidef ∧ (∀ i, (Y - D i).PosSemidef) ∧
        (∑ i, (T i * D i).trace) = Y.trace := by
  obtain ⟨T, Y, hY, hdom, _, htr⟩ := Cslib.Quantum.POVM.exists_optimal_trace_certificate D hD
  exact ⟨T.effect, Y, ⟨T.posSemidef, T.sum_effect⟩, hY, fun i => Matrix.le_iff.mp (hdom i), htr⟩

omit [Fintype H] [Fintype H'] in
theorem tensor_majorizes (Y D : Matrix H H ℂ) (Y' D' : Matrix H' H' ℂ)
    (hY : Y.PosSemidef) (hD' : D'.PosSemidef)
    (hD : (Y - D).PosSemidef) (hE : (Y' - D').PosSemidef) :
    (Y ⊗ₖ Y' - D ⊗ₖ D').PosSemidef := by
  have h := (hY.kronecker hE).add (hD.kronecker hD')
  convert h using 1
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]
  ring

theorem collective_score_le [DecidableEq H] [DecidableEq H']
    (D : I → Matrix H H ℂ) (D' : I' → Matrix H' H' ℂ)
    (Y : Matrix H H ℂ) (Y' : Matrix H' H' ℂ)
    (hY : Y.PosSemidef) (hY' : Y'.PosSemidef) (hD' : ∀ i, (D' i).PosSemidef)
    (hd : ∀ i, (Y - D i).PosSemidef) (hd' : ∀ i, (Y' - D' i).PosSemidef)
    (P : I × I' → Matrix (H × H') (H × H') ℂ) (hP : Comparison.IsPOVM P) :
    (∑ ij, (P ij * (D ij.1 ⊗ₖ D' ij.2)).trace.re) ≤ Y.trace.re * Y'.trace.re := by
  have h := Cslib.Quantum.POVM.sum_trace_mul_le_trace_of_le P (fun ij => D ij.1 ⊗ₖ D' ij.2)
    (Y ⊗ₖ Y') hP.1 (hP.2.le) (hY.kronecker hY')
    (fun ij => Matrix.le_iff.mpr (tensor_majorizes _ _ _ _ hY (hD' _) (hd _) (hd' _)))
  have hn : (Y'.trace).im = 0 := (Complex.nonneg_iff.mp hY'.trace_nonneg).2.symm
  have hh := Complex.re_le_re h
  simpa only [Complex.re_sum, Matrix.trace_kronecker, Complex.mul_re, hn, mul_zero, sub_zero] using
    hh

end Papers.LowTotalDegree.RevisedTensor
