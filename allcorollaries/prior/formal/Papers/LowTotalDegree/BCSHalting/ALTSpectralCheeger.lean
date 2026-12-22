module

public import Papers.LowTotalDegree.BCSHalting.ALTDiagonalCheeger
import Mathlib.Tactic

/-! Lift the exact diagonal Cheeger estimate to a Hermitian matrix in its
orthonormal eigenbasis. All estimates are on the actual unitary tuple. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTSpectralCheeger

open Matrix Round ALTNormalizedCoarea ALTMatrixCoarea ALTHermitianCoarea ALTDiagonalCheeger
open ALTTraceCoverage ALTProjectionThreshold BaseSpectralLayer BaseSpectralCutEstimate
open BaseSchmidtMismatch ALTSpectralRankTrace
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty d] [Nonempty k]
local notation "M" => Matrix d d ℂ

def ProjectionExpansion (U : k → unitary M) (c : ℝ) : Prop :=
  ∀ P : M, IsProj P → 2 * P.rank ≤ Fintype.card d →
    c * normalizedTrace P ≤ normalizedEnergy U P

omit [Nonempty d] in
theorem trace_cut (S : Finset d) : traceR (cut S) = S.card := by
  rw [show cut S = weight (bit S) from rfl, traceR_weight]
  have hF : (Finset.univ.filter fun i => i ∈ S) = S := by ext i; simp
  simp only [bit, ← Finset.sum_filter, hF, Finset.sum_const, nsmul_eq_mul, mul_one]

omit [Nonempty d] in
theorem proj_cut (S : Finset d) : IsProj (cut S) := ⟨cut_hermitian S, cut_idempotent S⟩

omit [Nonempty d] in
theorem rank_cut (S : Finset d) : (cut S).rank = S.card := by
  apply Nat.cast_injective (R := ℝ)
  rw [rank_proj_trace _ (proj_cut S).1 (proj_cut S).2, trace_cut]

theorem cut_of_projection (U : k → unitary M) (c : ℝ) (h : ProjectionExpansion U c) :
    CutExpansion U c := by
  intro S hS
  have hP := h (cut S) (proj_cut S) (by rwa [rank_cut])
  have hd : 0 < (Fintype.card d : ℝ) := by positivity
  have hk : 0 < (Fintype.card k : ℝ) := by positivity
  change c * (traceR (cut S) / Fintype.card d) ≤ energy U (cut S) / denom d k at hP
  rw [trace_cut] at hP
  have hMul := (le_div_iff₀ (show 0 < denom d k by unfold denom; positivity)).mp hP
  refine le_trans (le_of_eq ?_) hMul
  unfold denom
  field_simp

omit [Nonempty d] [Nonempty k] in
theorem pull_expansion (U : k → unitary M) (V : unitary M) (c : ℝ)
    (h : ProjectionExpansion U c) :
    ProjectionExpansion (pull V U) c := by
  intro P hP hRank
  have hPV : IsProj (basis V P) := by
    constructor
    · change star (basis V P) = _
      rw [← map_star]
      change basis V (Pᴴ) = _
      rw [hP.1]
    · rw [← map_mul, hP.2]
  have hp := h (basis V P) hPV (by rwa [basis_rank])
  change c * (traceR (basis V P) / Fintype.card d) ≤ energy U (basis V P) / denom d k at hp
  rw [traceR_basis, transported_energy] at hp
  exact hp

omit [Nonempty d] in
theorem norm_sq_weight (f : d → ℝ) : ‖weight f‖ ^ 2 = ∑ i, f i ^ 2 := by
  rw [frobenius_sq_trace, weight_hermitian]
  exact weight_trace_sq f

theorem hermitian_gap (U : k → unitary M) (c : ℝ) (hc : 0 ≤ c)
    (h : ProjectionExpansion U c) (X : M) (hX : X.IsHermitian) :
    c ^ 2 * (‖X - normalizedTrace X • (1 : M)‖ ^ 2 / Fintype.card d) ≤
      normalizedEnergy U X := by
  let V := hX.eigenvectorUnitary
  let f := hX.eigenvalues
  have hXX : X = basis V (weight f) := hX.spectral_theorem
  have hTrace : normalizedTrace X = mean f := by
    change traceR X / Fintype.card d = _
    rw [hXX, traceR_basis, traceR_weight]
    rfl
  have hOne : (mean f) • (1 : M) = basis V (weight (fun _ => mean f)) := by
    have hw : (mean f) • (1 : M) = weight (fun _ => mean f) := by
      rw [← weight_one, weight_smul]
      simp only [mul_one]
    rw [← hw]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_one]
  have hShift :
      X - normalizedTrace X • (1 : M) = basis V (weight (fun i => f i - mean f)) := by
    rw [hTrace, hOne, hXX, ← map_sub, ALTSpectralCutOrder.weight_sub]
    rfl
  have hD := diagonal_mean_gap (pull V U) c hc
    (cut_of_projection _ c (pull_expansion U V c h)) f
  rw [← transported_energy V U, ← hXX] at hD
  rw [hShift, basis_norm, norm_sq_weight]
  unfold normalizedEnergy denom
  have hdk : 0 < 4 * (Fintype.card k : ℝ) * Fintype.card d := by positivity
  apply (le_div_iff₀ hdk).mpr
  refine le_trans (le_of_eq ?_) hD
  have hd : (Fintype.card d : ℝ) ≠ 0 := by positivity
  field_simp

end Papers.LowTotalDegree.BCSHalting.ALTSpectralCheeger
