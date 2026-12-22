module

public import Papers.LowTotalDegree.BCSHalting.ALTTraceCoverage
public import Papers.LowTotalDegree.BCSHalting.ALTPositiveResolventSteps
import Mathlib.Tactic

/-! Exact finite rank versus trace for spectral supports, and trace cost of
discarding the part of a positive contraction below a spectral threshold. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTSpectralRankTrace

open Matrix ALTHermitianCoarea ALTTraceCoverage BaseSchmidtMismatch BaseSpectralLayer
open scoped MatrixOrder ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

theorem basis_rank (u : unitary Mat) (A : Mat) : (basis u A).rank = A.rank := by
  have hU := (Matrix.isUnit_iff_isUnit_det (u : Mat)).mp (Unitary.isUnit_coe (U := u))
  have hV := (Matrix.isUnit_iff_isUnit_det ((star u : unitary Mat) : Mat)).mp
    (Unitary.isUnit_coe (U := star u))
  change (((u : Mat) * A) * ((star u : unitary Mat) : Mat)).rank = A.rank
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hV,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU]

def supportBit (v : n → ℝ) (i : n) : ℝ := if v i = 0 then 0 else 1

theorem supportBit_sum (v : n → ℝ) : (∑ i, supportBit v i) = ((weight v).rank : ℝ) := by
  classical
  unfold weight
  rw [Matrix.rank_diagonal]
  have h (i : n) : supportBit v i = if (↑(v i) : ℂ) ≠ 0 then 1 else 0 := by
    by_cases hi : v i = 0 <;> simp [supportBit, hi]
  simp_rw [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast
  exact (Fintype.card_subtype _).symm

theorem weight_mul (v w : n → ℝ) : weight v * weight w = weight (fun i => v i * w i) := by
  simp only [weight, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]

omit [Fintype n] in
theorem weight_add (v w : n → ℝ) : weight v + weight w = weight (fun i => v i + w i) := by
  simp only [weight, Matrix.diagonal_add, Complex.ofReal_add]

omit [Fintype n] in
theorem weight_smul (c : ℝ) (v : n → ℝ) : c • weight v = weight (fun i => c * v i) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  unfold weight
  rw [← Matrix.diagonal_smul]
  congr 1
  funext i
  change (↑c : ℂ) * ↑(v i) = ↑(c * v i)
  exact (Complex.ofReal_mul _ _).symm

theorem eigenvalue_le_one (X : Mat) (hX : X.IsHermitian) (hle : X ≤ 1) (i : n) :
    hX.eigenvalues i ≤ 1 := by
  let U := hX.eigenvectorUnitary
  let v := hX.eigenvalues
  have h := Matrix.le_iff.mp hle
  have hE : X = basis U (weight v) := hX.spectral_theorem
  rw [hE, ← map_one (basis U), ← map_sub] at h
  have hp : (1 - weight v).PosSemidef :=
    (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe (U := U))).mp h
  have hi := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := i))).1
  simp only [Matrix.sub_apply, weight, Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hi
  exact sub_nonneg.mp hi

omit [DecidableEq n] in
theorem rank_proj_trace (F : Mat) (hF : F.IsHermitian) (hf : F * F = F) :
    (F.rank : ℝ) = traceR F := by
  classical
  let U := hF.eigenvectorUnitary
  let v := hF.eigenvalues
  have hE : F = basis U (weight v) := hF.spectral_theorem
  have h : weight v * weight v = weight v := by
    rw [hE, ← map_mul] at hf
    exact (basis U).injective hf
  have hv (i : n) : v i * v i = v i := by
    have hi := congrArg (fun A : Mat => (A i i).re) h
    rw [weight_mul] at hi
    simpa only [weight, Matrix.diagonal_apply_eq, Complex.ofReal_re] using hi
  have hB (i : n) : supportBit v i = v i := by
    by_cases hi : v i = 0
    · simp [supportBit, hi]
    · have hm : v i * (v i - 1) = 0 := by nlinarith [hv i]
      have hj := (mul_eq_zero.mp hm).resolve_left hi
      simp [supportBit, show v i = 1 by linarith]
  rw [hE, basis_rank, traceR_basis, traceR_weight, ← supportBit_sum]
  simp only [hB]

theorem traceR_le_rank (X : Mat) (hX : X.IsHermitian) (hle : X ≤ 1) :
    traceR X ≤ X.rank := by
  let v := hX.eigenvalues
  have hE : X = basis hX.eigenvectorUnitary (weight v) := hX.spectral_theorem
  have hv (i : n) : v i ≤ supportBit v i := by
    by_cases hi : v i = 0
    · simp [supportBit, hi]
    · simpa only [supportBit, ite_eq_right hi] using eigenvalue_le_one _ hX hle i
  rw [hE, basis_rank, traceR_basis, traceR_weight, ← supportBit_sum]
  exact Finset.sum_le_sum fun i _ => hv i

def cutLoss {X : Mat} (hX : X.IsHermitian) (s : ℝ) : Mat :=
  basis hX.eigenvectorUnitary (weight (fun i => s * supportBit hX.eigenvalues i))

theorem cutLoss_pos (X : Mat) (hX : X.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    (cutLoss hX s).PosSemidef := by
  apply basis_weight_pos
  intro i
  unfold supportBit
  split <;> positivity

theorem cutLoss_trace (X : Mat) (hX : X.IsHermitian) (s : ℝ) :
    traceR (cutLoss hX s) = s * X.rank := by
  have hR : X.rank = (weight hX.eigenvalues).rank := by
    conv_lhs => rw [hX.spectral_theorem]
    exact basis_rank _ _
  rw [cutLoss, traceR_basis, traceR_weight, ← Finset.mul_sum, supportBit_sum, ← hR]

theorem le_cut_add_loss (X : Mat) (hX : X.IsHermitian) (hle : X ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    X ≤ spectralCut hX s + cutLoss hX s := by
  let U := hX.eigenvectorUnitary
  let v := hX.eigenvalues
  let S := ALTSpectralCoarea.cut v s
  have hX' : X = basis U (weight v) := hX.spectral_theorem
  have hQ : spectralCut hX s = basis U (weight (bit S)) := rfl
  have hL : cutLoss hX s = basis U (weight (fun i => s * supportBit v i)) := rfl
  rw [hQ, hL, ← map_add, weight_add, hX']
  apply basis_weight_order
  intro i
  by_cases hi : s ≤ v i
  · have hMem : i ∈ S := by simp [S, ALTSpectralCoarea.cut, hi]
    rw [bit, ite_eq_left hMem]
    have h0 : 0 ≤ s * supportBit v i := by unfold supportBit; split <;> positivity
    exact (eigenvalue_le_one X hX hle i).trans (le_add_of_nonneg_right h0)
  · have hMem : i ∉ S := by simp [S, ALTSpectralCoarea.cut, hi]
    rw [bit, ite_eq_right hMem, zero_add]
    by_cases hz : v i = 0
    · simp [supportBit, hz]
    · simpa only [supportBit, ite_eq_right hz, mul_one] using le_of_not_ge hi

end Papers.LowTotalDegree.BCSHalting.ALTSpectralRankTrace
