module

public import Papers.LowTotalDegree.BCSHalting.CVYFullSpectralWeightedLeakage
public import Papers.LowTotalDegree.BCSHalting.BaseSpectralCutEstimate
import Mathlib.Tactic

/-! Exact diagonal form of the CVY spectral projection estimates:
trace first moment, weighted relator defect, and off-diagonal leakage. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullSpectralMatrixSlice

open Matrix Finset BaseSchmidtMismatch CVYFullSpectralThreshold
open CVYFullSpectralClipScalar CVYFullSpectralWeightedLeakage
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

def cutMat (S : Sample n) : M := weight (cutBit S)

def actualCut (S : Sample n) : Finset n :=
  Finset.univ.filter (fun i => some (some i) ∈ S)

theorem actualCut_bit (S : Sample n) (i : n) :
    BaseSpectralLayer.bit (actualCut S) i = cutBit S i := by
  simp [actualCut, cutBit, BaseSpectralLayer.bit]

theorem cutMat_eq (S : Sample n) : cutMat S = BaseSpectralCutEstimate.cut (actualCut S) := by
  simp only [cutMat, BaseSpectralCutEstimate.cut,
    show BaseSpectralLayer.bit (actualCut S) = cutBit S from funext (actualCut_bit S)]

omit [Fintype n] in
theorem cutMat_hermitian (S : Sample n) : (cutMat S)ᴴ = cutMat S := by
  unfold cutMat
  exact weight_hermitian _

theorem cutMat_idempotent (S : Sample n) : cutMat S * cutMat S = cutMat S := by
  rw [cutMat_eq]
  exact BaseSpectralCutEstimate.cut_idempotent _

theorem trace_cutMat (S : Sample n) : (cutMat S).trace.re = ∑ i, cutBit S i := by
  simp only [cutMat, weight, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]

theorem trace_mean (a : n → ℝ) (L : ThresholdLaw (fun i => clip (a i))) :
    (∑ S, L.mass S * (cutMat S).trace.re) =
      (weight a * weight a).trace.re + totalSurplus a := by
  simp only [trace_cutMat, Finset.mul_sum, weight_trace_sq, totalSurplus]
  rw [Finset.sum_comm]
  simp only [L.marginal, clip_eq, Finset.sum_add_distrib]

private theorem frob_sq (X : M) : ‖X‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (X i j) := by
  classical
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Complex.sq_norm]
  · positivity

omit [Fintype n] [DecidableEq n] in
def entryWeight (X : M) (ij : n × n) : ℝ := Complex.normSq (X ij.1 ij.2)

omit [Fintype n] [DecidableEq n] in
theorem entryWeight_nonneg (X : M) (ij : n × n) : 0 ≤ entryWeight X ij :=
  Complex.normSq_nonneg _

theorem unitary_row (V : unitary M) (i : n) : ∑ j, entryWeight (V : M) (i, j) = 1 := by
  have h := (Unitary.mul_star_self_of_mem V.property : (V : M) * star (V : M) = 1)
  have hDiag := congrArg (fun X : M => (X i i).re) h
  simpa only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum,
    Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re, entryWeight] using hDiag

theorem energy_eq (X : M) (a : n → ℝ) :
    energy (entryWeight X) a = ‖weight a * X - X * weight a‖ ^ 2 := by
  rw [frob_sq, energy, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [weight, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, entryWeight]
  rw [mul_comm (X i j) (↑(a j) : ℂ), ← sub_mul, ← Complex.ofReal_sub, Complex.normSq_mul,
    Complex.normSq_ofReal]
  ring

omit [Fintype n] in
theorem complement_cut (S : Sample n) :
    1 - cutMat S = weight (fun i => 1 - cutBit S i) := by
  rw [cutMat]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [weight, Complex.ofReal_sub]
  · simp [weight, hij]

omit [Fintype n] in
theorem bit_mul_self (S : Sample n) (i : n) :
    cutBit S i * cutBit S i = cutBit S i := by
  by_cases h : some (some i) ∈ S <;> simp [cutBit, BaseSpectralLayer.bit, h]

omit [Fintype n] in
theorem complement_bit_mul_self (S : Sample n) (i : n) :
    (1 - cutBit S i) * (1 - cutBit S i) = 1 - cutBit S i := by
  by_cases h : some (some i) ∈ S <;> simp [cutBit, BaseSpectralLayer.bit, h]

theorem leakage_eq (X : M) (S : Sample n) :
    ‖(1 - cutMat S) * X * cutMat S‖ ^ 2 = leakage (entryWeight X) S := by
  rw [frob_sq, leakage, Fintype.sum_prod_type, complement_cut]
  simp only [cutMat, weight, Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, bit_mul_self, complement_bit_mul_self, entryWeight]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem right_cut_sq (X : M) (S : Sample n) :
    ‖X * cutMat S‖ ^ 2 = ∑ ij : n × n, entryWeight X ij * cutBit S ij.2 := by
  rw [cutMat_eq, BaseSpectralCutEstimate.right_cut_sq, Fintype.sum_prod_type]
  simp only [entryWeight, actualCut_bit]

theorem right_mean_le (X : M) (a : n → ℝ) (L : ThresholdLaw (fun i => clip (a i))) :
    (∑ S, L.mass S * ‖X * cutMat S‖ ^ 2) ≤ 2 * ‖X * weight a‖ ^ 2 := by
  have hWeighted : ‖X * weight a‖ ^ 2 =
      ∑ ij : n × n, entryWeight X ij * (a ij.2 ^ 2) := by
    rw [frob_sq, Fintype.sum_prod_type]
    simp only [weight, Matrix.mul_diagonal, Complex.normSq_mul, Complex.normSq_ofReal,
      entryWeight, pow_two]
  simp only [right_cut_sq, hWeighted, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ij _
  have h : (∑ S, L.mass S * (entryWeight X ij * cutBit S ij.2)) =
      entryWeight X ij * clip (a ij.2) := by
    rw [← L.marginal ij.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (clip_le_two_square _) (entryWeight_nonneg _ _)

theorem matrix_leakage_mean_le (V : unitary M) (a : n → ℝ)
    (h₀ : ∀ i, 0 ≤ a i) (h₁ : ∀ i, a i ≤ 1) (L : ThresholdLaw (fun i => clip (a i))) :
    (∑ S, L.mass S * ‖(1 - cutMat S) * (V : M) * cutMat S‖ ^ 2) ≤
      4 * √(totalSurplus a) * ‖weight a * (V : M) - (V : M) * weight a‖ +
        4 * ‖weight a * (V : M) - (V : M) * weight a‖ ^ 2 := by
  simp only [leakage_eq]
  have h := average_leakage_le (entryWeight (V : M)) (entryWeight_nonneg _) (unitary_row V)
    a h₀ h₁ L
  rw [energy_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
  exact h

end Papers.LowTotalDegree.BCSHalting.CVYFullSpectralMatrixSlice
