module

public import Papers.LowTotalDegree.BCSHalting.CVYFullSpectralMatrixSlice
public import Papers.LowTotalDegree.BCSHalting.ALTSpectralRankTrace
import Mathlib.Tactic

/-! Ambient CVY spectral projection, preserving the physical trace and
normalized norm while sharing the finite threshold across all tests. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullSpectralAmbientSlice

open Matrix Finset BaseSchmidtMismatch ALTHermitianCoarea ALTTraceCoverage ALTSpectralRankTrace
open CVYFullSpectralThreshold CVYFullSpectralClipScalar CVYFullSpectralWeightedLeakage
open CVYFullSpectralMatrixSlice
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
local notation "D" => (Fintype.card n : ℝ)

def tau (X : M) : ℝ := X.trace.re / D

def normSq (X : M) : ℝ := ‖X‖ ^ 2 / D

def projection {A : M} (hA : A.IsHermitian) (S : Sample n) : M :=
  basis hA.eigenvectorUnitary (cutMat S)

def projectionAt {A : M} (hA : A.IsHermitian) (t : ℝ) : M :=
  basis hA.eigenvectorUnitary (weight (fun i => if t ≤ clip (hA.eigenvalues i) then 1 else 0))

theorem law_exists (A : M) (hA : A.PosSemidef) (hcap : A ≤ 1) :
    Nonempty (ThresholdLaw (fun i => clip (hA.isHermitian.eigenvalues i))) :=
  exists_thresholdLaw _
    (fun i => clip_nonneg (hA.eigenvalues_nonneg i) (eigenvalue_le_one _ _ hcap i))
    (fun _ => clip_le_one _)

theorem projection_isProj {A : M} (hA : A.IsHermitian) (S : Sample n) :
    (projection hA S).IsHermitian ∧ projection hA S * projection hA S = projection hA S := by
  constructor
  · change star (basis _ (cutMat _)) = basis _ (cutMat _)
    rw [← map_star]
    exact congrArg (basis hA.eigenvectorUnitary) (cutMat_hermitian S)
  · unfold projection
    rw [← map_mul, cutMat_idempotent]

theorem projection_realized {A : M} (hA : A.IsHermitian)
    (L : ThresholdLaw (fun i => clip (hA.eigenvalues i))) (S : Sample n) (hS : 0 < L.mass S) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ projection hA S = projectionAt hA t := by
  obtain ⟨t, h₀, h₁, hT⟩ := L.realized S hS
  refine ⟨t, h₀, h₁, ?_⟩
  simp only [projection, projectionAt, cutMat]
  congr 2
  funext i
  simp only [cutBit, BaseSpectralLayer.bit, hT]

omit [Fintype n] in
private theorem weight_sub (a b : n → ℝ) :
    weight a - weight b = weight (fun i => a i - b i) := by
  simp only [weight, Complex.ofReal_sub, Matrix.diagonal_sub]

theorem surplus_trace {A : M} (hA : A.IsHermitian) :
    totalSurplus hA.eigenvalues = (A * A * (1 - A * A)).trace.re := by
  let W := weight hA.eigenvalues
  have hZ : W * W * (1 - W * W) = weight (fun i => surplus (hA.eigenvalues i)) := by
    have hPow : W * W = weight (fun i => hA.eigenvalues i ^ 2) := by
      simp only [W, weight_mul, pow_two]
    have hOne : (1 : M) = weight (fun _ : n => 1) := by simp [weight]
    have hSub : 1 - W * W = weight (fun i => 1 - hA.eigenvalues i ^ 2) := by
      rw [hPow, hOne, weight_sub]
    rw [hSub, hPow, weight_mul]
    rfl
  let F := basis hA.eigenvectorUnitary
  have ha : F W = A := hA.spectral_theorem.symm
  calc
    _ = traceR (W * W * (1 - W * W)) := by
      rw [hZ, traceR_weight]
      rfl
    _ = traceR (F (W * W * (1 - W * W))) := (traceR_basis _ _).symm
    _ = _ := by rw [map_mul, map_mul, map_sub, map_one, map_mul, ha]; rfl

theorem trace_mean_normalized {A : M} (hA : A.IsHermitian)
    (L : ThresholdLaw (fun i => clip (hA.eigenvalues i))) :
    (∑ S, L.mass S * tau (projection hA S)) =
      tau (A * A) + tau (A * A * (1 - A * A)) := by
  have hTrace (S : Sample n) : (projection hA S).trace.re = (cutMat S).trace.re :=
    traceR_basis _ _
  let F := basis hA.eigenvectorUnitary
  have ha : F (weight hA.eigenvalues) = A := hA.spectral_theorem.symm
  have hA2 : (A * A).trace.re = (weight hA.eigenvalues * weight hA.eigenvalues).trace.re := by
    have h := traceR_basis hA.eigenvectorUnitary
      (weight hA.eigenvalues * weight hA.eigenvalues)
    change (F (weight hA.eigenvalues * weight hA.eigenvalues)).trace.re = _ at h
    rwa [map_mul, ha] at h
  simp only [tau, hTrace, ← mul_div_assoc, ← Finset.sum_div, trace_mean]
  rw [hA2, surplus_trace hA, add_div]

theorem right_mean_normalized {A : M} (hA : A.IsHermitian)
    (L : ThresholdLaw (fun i => clip (hA.eigenvalues i))) (X : M) :
    (∑ S, L.mass S * normSq (X * projection hA S)) ≤ 2 * normSq (X * A) := by
  let u := hA.eigenvectorUnitary
  let F := basis u
  let Y := F.symm X
  have hY : F Y = X := F.apply_symm_apply X
  have hP (S : Sample n) : ‖X * projection hA S‖ = ‖Y * cutMat S‖ := by
    have hn := basis_norm u (Y * cutMat S)
    change ‖F (Y * cutMat S)‖ = ‖Y * cutMat S‖ at hn
    simpa only [map_mul, hY, projection] using hn
  have ha : F (weight hA.eigenvalues) = A := hA.spectral_theorem.symm
  have hXA : ‖X * A‖ = ‖Y * weight hA.eigenvalues‖ := by
    have hn := basis_norm u (Y * weight hA.eigenvalues)
    change ‖F (Y * weight hA.eigenvalues)‖ = ‖Y * weight hA.eigenvalues‖ at hn
    rwa [map_mul, hY, ha] at hn
  simp only [normSq, hP, hXA, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (right_mean_le Y hA.eigenvalues L) (by positivity)

set_option maxHeartbeats 650000 in
-- Transport in the common eigenbasis and divide by its ambient dimension.
theorem leakage_mean_normalized (A : M) (hA : A.PosSemidef) (hcap : A ≤ 1)
    (L : ThresholdLaw (fun i => clip (hA.isHermitian.eigenvalues i))) (V : unitary M) :
    (∑ S, L.mass S * normSq
      ((1 - projection hA.isHermitian S) * (V : M) * projection hA.isHermitian S)) ≤
      4 * √(tau (A * A * (1 - A * A))) * √(normSq (A * (V : M) - (V : M) * A)) +
        4 * normSq (A * (V : M) - (V : M) * A) := by
  let u := hA.isHermitian.eigenvectorUnitary
  let a := hA.isHermitian.eigenvalues
  let F := basis u
  let U : unitary M := ⟨F.symm (V : M), Unitary.map_mem F.symm V.property⟩
  have hU : F (U : M) = (V : M) := F.apply_symm_apply _
  have ha : F (weight a) = A := hA.isHermitian.spectral_theorem.symm
  have hL (S : Sample n) :
      ‖(1 - projection hA.isHermitian S) * (V : M) * projection hA.isHermitian S‖ =
        ‖(1 - cutMat S) * (U : M) * cutMat S‖ := by
    have hn := basis_norm u ((1 - cutMat S) * (U : M) * cutMat S)
    change ‖F ((1 - cutMat S) * (U : M) * cutMat S)‖ = _ at hn
    simpa only [map_mul, map_sub, map_one, hU, projection] using hn
  have hC : ‖A * (V : M) - (V : M) * A‖ = ‖weight a * (U : M) - (U : M) * weight a‖ := by
    have hn := basis_norm u (weight a * (U : M) - (U : M) * weight a)
    change ‖F (weight a * (U : M) - (U : M) * weight a)‖ = _ at hn
    rwa [map_sub, map_mul, map_mul, ha, hU] at hn
  have hNonW : 0 ≤ totalSurplus a := Finset.sum_nonneg fun i _ =>
    surplus_nonneg (hA.eigenvalues_nonneg i) (eigenvalue_le_one A _ hcap i)
  have hBound := matrix_leakage_mean_le U a hA.eigenvalues_nonneg
    (eigenvalue_le_one A _ hcap) L
  rw [← hC] at hBound
  let c := ‖A * (V : M) - (V : M) * A‖
  have hD : 0 ≤ D := by positivity
  have hNormalize : (4 * √(totalSurplus a) * c + 4 * c ^ 2) / D =
      4 * √(totalSurplus a / D) * √(c ^ 2 / D) + 4 * (c ^ 2 / D) := by
    rw [Real.sqrt_div hNonW, Real.sqrt_div (sq_nonneg c), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _), add_div]
    rw [show 4 * (√(totalSurplus a) / √D) * (c / √D) =
      (4 * √(totalSurplus a) * c) / (√D * √D) by ring, Real.mul_self_sqrt hD]
    ring
  simp only [normSq, tau, hL, ← mul_div_assoc, ← Finset.sum_div]
  rw [← surplus_trace hA.isHermitian]
  change _ / D ≤ 4 * √(totalSurplus a / D) * √(c ^ 2 / D) + (4 * c ^ 2) / D
  rw [mul_div_assoc (4 : ℝ) (c ^ 2) D, ← hNormalize]
  exact div_le_div_of_nonneg_right hBound hD

end Papers.LowTotalDegree.BCSHalting.CVYFullSpectralAmbientSlice
