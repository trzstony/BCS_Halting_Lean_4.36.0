module

public import Papers.LowTotalDegree.BCSHalting.ALTPolarSupport
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold
import Mathlib.Tactic

/-! Moment estimate for polar completion. The scalar inequality
(s−1)² ≤ (s²−1)² follows at matrix level from a positive product,
without choosing a second compatible eigenbasis. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTPolarMomentError

open Matrix Round SlofstraSixRows ALTTraceCoverage ALTSpectralRankTrace
open ALTProjectionThreshold ALTPolarSupport
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

theorem positive_square_support_error (A s : M) (hA : A.PosSemidef) (hs : IsProj s)
    (hL : s * A = A) (hR : A * s = A) :
    ‖A - s‖ ^ 2 ≤ ‖A * A - s‖ ^ 2 := by
  have hAA : (A * A).PosSemidef := by
    simpa only [hA.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self A
  have hB : (A * A + (2 : ℝ) • A).PosSemidef := hAA.add (hA.smul (by norm_num))
  have hAS : (A - s)ᴴ = A - s := by rw [Matrix.conjTranspose_sub, hA.isHermitian.eq, hs.1]
  have hAAS : (A * A - s)ᴴ = A * A - s := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hA.isHermitian.eq, hs.1]
  have hAlg : (A * A - s)ᴴ * (A * A - s) - (A - s)ᴴ * (A - s) =
      (A - s)ᴴ * (A * A + (2 : ℝ) • A) * (A - s) := by
    have hLA (W : M) : s * (A * W) = A * W := by rw [← Matrix.mul_assoc, hL]
    rw [hAS, hAAS]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc, mul_smul_comm, smul_mul_assoc, hR, hL, hs.2, hLA]
    module
  have hPos := (hB.conjTranspose_mul_mul_same (A - s)).trace_nonneg
  rw [← hAlg] at hPos
  have h := (Complex.nonneg_iff.mp hPos).1
  exact sub_nonneg.mp (by
    simpa only [Matrix.trace_sub, Complex.sub_re, ← frobenius_sq_trace] using h)

theorem polar_support_moment_error (v p q : M) (P : PolarSupport v p q) :
    ‖v - (P.polar : M) * P.support‖ ^ 2 ≤
      ‖vᴴ * v‖ ^ 2 - 2 * ‖v‖ ^ 2 + P.support.rank := by
  let A := CFC.abs v
  let s := P.support
  have hA : A.PosSemidef := Matrix.posSemidef_abs v
  have hs : IsProj s := P.projection
  have hL : s * A = A := P.abs_left
  have hR : A * s = A := P.abs_right
  have hV : (P.polar : M) * A = v := P.polar_abs
  have hAA : A * A = vᴴ * v := Matrix.abs_mul_self v
  have hError : v - (P.polar : M) * s = (P.polar : M) * (A - s) := by
    rw [Matrix.mul_sub, hV]
  rw [hError, frobenius_unitary_mul]
  apply (positive_square_support_error A s hA hs hL hR).trans_eq
  have hT : s.trace.re = (s.rank : ℝ) := (rank_proj_trace s hs.1 hs.2).symm
  have hH : (A * A)ᴴ = A * A := by rw [Matrix.conjTranspose_mul, hA.isHermitian.eq]
  have hAAs : A * A * s = A * A := by rw [Matrix.mul_assoc, hR]
  have hsAA : s * (A * A) = A * A := by rw [← Matrix.mul_assoc, hL]
  rw [frobenius_sq_trace, Matrix.conjTranspose_sub, hH, hs.1, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, hAAs, hsAA, hs.2]
  simp only [Matrix.trace_sub, Complex.sub_re]
  rw [hT]
  have he : ((A * A) * (A * A)).trace.re = ‖vᴴ * v‖ ^ 2 := by
    rw [← hAA, frobenius_sq_trace, hH]
  rw [he, hAA, ← frobenius_sq_trace v]
  ring

end Papers.LowTotalDegree.BCSHalting.ALTPolarMomentError
