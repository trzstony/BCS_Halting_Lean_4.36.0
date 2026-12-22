module

public import Papers.LowTotalDegree.BCSHalting.ALTReconstructMoment
public import Papers.LowTotalDegree.BCSHalting.ALTSpectralCheeger
import Mathlib.Tactic

/-! Exact rank Cauchy--Schwarz and the rank comparison in ALT (5.4).
The number of nonzero eigenvalues is the actual rank, not an ambient
dimension surrogate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTReconstructRank

open Matrix Finset ALTHermitianCoarea ALTTraceCoverage ALTSpectralRankTrace
open ALTReconstructMoment ALTSpectralCheeger BaseSchmidtMismatch BaseSpectralLayer
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

theorem trace_sq_le_rank_norm_sq (A : M) (hA : A.IsHermitian) :
    A.trace.re ^ 2 ≤ (A.rank : ℝ) * ‖A‖ ^ 2 := by
  classical
  let v := hA.eigenvalues
  let u := hA.eigenvectorUnitary
  have hSpec : A = basis u (weight v) := hA.spectral_theorem
  have h₀ (i : d) : supportBit v i * v i = v i := by
    by_cases hi : v i = 0 <;> simp [supportBit, hi]
  have h₁ (i : d) : supportBit v i ^ 2 = supportBit v i := by
    by_cases hi : v i = 0 <;> simp [supportBit, hi]
  change traceR A ^ 2 ≤ _
  rw [hSpec, traceR_basis, traceR_weight, basis_rank, basis_norm, norm_sq_weight]
  have h := sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset d) (supportBit v) v
  simp_rw [h₀, h₁, supportBit_sum] at h
  exact h

theorem rectangular_rank_sq (v p q : M) (hL : p * v = v) (hR : v * q = v) :
    ‖v‖ ^ 4 ≤ ((min p.rank q.rank : ℕ) : ℝ) * ‖vᴴ * v‖ ^ 2 := by
  have h₁ : v.rank ≤ p.rank := by
    rw [← hL]
    exact Matrix.rank_mul_le_left p v
  have h₂ : v.rank ≤ q.rank := by
    rw [← hR]
    exact Matrix.rank_mul_le_right v q
  have h := trace_sq_le_rank_norm_sq (vᴴ * v)
    (Matrix.posSemidef_conjTranspose_mul_self v).isHermitian
  rw [Matrix.rank_conjTranspose_mul_self, ← ALTProjectionThreshold.frobenius_sq_trace v] at h
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_min h₁ h₂) (sq_nonneg _))

theorem rectangular_rank_ratio (v p q F : M) (lam σ : ℝ)
    (hL : p * v = v) (hR : v * q = v) (hSchwarz : lam ^ 2 • (vᴴ * v) ≤ F)
    (hScalar : ‖F - q‖ ≤ σ * ‖vᴴ * v‖)
    (hNorm : ‖v‖ ^ 2 = ((max p.rank q.rank : ℕ) : ℝ)) (hM : 0 < max p.rank q.rank) :
    lam ^ 2 - σ ≤ ((min p.rank q.rank : ℕ) : ℝ) / ((max p.rank q.rank : ℕ) : ℝ) := by
  let m : ℝ := (max p.rank q.rank : ℕ)
  let t : ℝ := (min p.rank q.rank : ℕ)
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hM
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hF := rectangular_fourth_moment v q F lam σ hR hSchwarz hScalar
  have hC := rectangular_rank_sq v p q hL hR
  change ‖v‖ ^ 2 = m at hNorm
  change lam ^ 2 - σ ≤ t / m
  by_cases h : 0 ≤ lam ^ 2 - σ
  · have hC' : m ^ 2 ≤ t * ‖vᴴ * v‖ ^ 2 := by
      rw [← hNorm, ← pow_mul]
      exact hC
    have hF' : (lam ^ 2 - σ) * ‖vᴴ * v‖ ^ 2 ≤ m := by simpa only [hNorm] using hF
    have hBound : (lam ^ 2 - σ) * (m * m) ≤ (t * m) := by
      calc
        _ ≤ (lam ^ 2 - σ) * (t * ‖vᴴ * v‖ ^ 2) := by
          rw [← sq]
          exact mul_le_mul_of_nonneg_left hC' h
        _ = t * ((lam ^ 2 - σ) * ‖vᴴ * v‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hF' ht
    apply (le_div_iff₀ hm).mpr
    apply (mul_le_mul_iff_right₀ hm).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hBound
  · exact (le_of_not_ge h).trans (div_nonneg ht hm.le)

end Papers.LowTotalDegree.BCSHalting.ALTReconstructRank
