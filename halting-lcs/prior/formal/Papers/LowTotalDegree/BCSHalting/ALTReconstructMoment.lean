module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventDissipation
public import Papers.LowTotalDegree.BCSHalting.ALTTraceCoverage
import Mathlib.Tactic

/-! The fourth-moment inequality in ALT (5.4). The Schwarz step and the
scalar-diagonal error are the actual hypotheses on the chosen rectangle;
trace monotonicity and Hilbert--Schmidt Cauchy--Schwarz give the estimate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTReconstructMoment

open Matrix ALTTraceCoverage ALTProjectionThreshold ALTResolventDissipation
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

theorem fourth_moment_bound (A e F : M) (hA : A.PosSemidef) (hAe : A * e = A)
    (lam σ : ℝ) (hSchwarz : lam ^ 2 • A ≤ F) (hScalar : ‖F - e‖ ≤ σ * ‖A‖) :
    (lam ^ 2 - σ) * ‖A‖ ^ 2 ≤ A.trace.re := by
  have hMon := traceR_left_mono A _ _ hA hSchwarz
  have hNorm : (A * A).trace.re = ‖A‖ ^ 2 := by
    rw [frobenius_sq_trace, hA.isHermitian.eq]
  have hE : traceR (A * (lam ^ 2 • A)) = lam ^ 2 * ‖A‖ ^ 2 := by
    rw [mul_smul_comm, traceR, Matrix.trace_smul, Complex.smul_re, hNorm, smul_eq_mul]
  have hAF : traceR (A * F) = A.trace.re + (A * (F - e)).trace.re := by
    simp only [traceR, Matrix.mul_sub, hAe, Matrix.trace_sub, Complex.sub_re]
    ring
  have hCS := trace_cauchy A (F - e)
  rw [hA.isHermitian.eq] at hCS
  have hErr : (A * (F - e)).trace.re ≤ σ * ‖A‖ ^ 2 := by
    calc
      _ ≤ ‖A‖ * ‖F - e‖ := (le_abs_self _).trans hCS
      _ ≤ ‖A‖ * (σ * ‖A‖) := mul_le_mul_of_nonneg_left hScalar (norm_nonneg _)
      _ = _ := by ring
  rw [hE, hAF] at hMon
  nlinarith only [hMon, hErr]

theorem rectangular_fourth_moment (v e F : M) (lam σ : ℝ)
    (hV : v * e = v) (hSchwarz : lam ^ 2 • (vᴴ * v) ≤ F)
    (hScalar : ‖F - e‖ ≤ σ * ‖vᴴ * v‖) :
    (lam ^ 2 - σ) * ‖vᴴ * v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [frobenius_sq_trace v]
  exact fourth_moment_bound (vᴴ * v) e F (Matrix.posSemidef_conjTranspose_mul_self v)
    (by rw [Matrix.mul_assoc, hV]) lam σ hSchwarz hScalar

end Papers.LowTotalDegree.BCSHalting.ALTReconstructMoment
