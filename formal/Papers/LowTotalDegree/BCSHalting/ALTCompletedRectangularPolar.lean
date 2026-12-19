module

public import Papers.LowTotalDegree.BCSHalting.ALTPartialIsometryExtension
public import Papers.LowTotalDegree.BCSHalting.ALTPolarMomentError
public import Papers.LowTotalDegree.BCSHalting.ALTActualPowerProductEnergy
import Mathlib.Tactic

/-! Actual rectangular polar completion to the rank of the smaller
block, with the literal fourth-moment Frobenius error of ALT (5.6). -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCompletedRectangularPolar

open Matrix Round ALTPolarSupport ALTPartialIsometryExtension ALTPolarMomentError
open ALTActualPowerProductEnergy ALTActualSymmetricPower ALTBadRectangleDefect
open ALTOrthogonalPieces ALTProjectionThreshold ALTSpectralRankTrace ALTHermitianCoarea
open ALTSignedMatrixFamily
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

theorem completed_rectangular_polar (v p q : M) (hp : IsProj p) (hq : IsProj q)
    (hL : p * v = v) (hR : v * q = v) (hDim : q.rank ≤ p.rank) :
    ∃ Z : M, Contraction Z ∧ Zᴴ * Z = q ∧ p * Z = Z ∧
      ‖v - Z‖ ^ 2 ≤ ‖vᴴ * v‖ ^ 2 - 2 * ‖v‖ ^ 2 + q.rank := by
  obtain ⟨P⟩ := exists_polar_support v p q hq hL hR
  let U := P.polar
  let s := P.support
  let W := (U : M) * s
  let t := basis U s
  have hs : IsProj s := P.projection
  have ht : IsProj t := by
    refine ⟨?_, ?_⟩
    · change star (basis U s) = basis U s
      rw [← map_star]
      exact congrArg (basis U) hs.1
    · rw [← map_mul, hs.2]
  have hU : (U : M)ᴴ * (U : M) = 1 := Unitary.coe_star_mul_self U
  have hWs : Wᴴ * W = s := by
    unfold W
    rw [Matrix.conjTranspose_mul, hs.1, Matrix.mul_assoc, ← Matrix.mul_assoc (U : M)ᴴ (U : M),
      hU, Matrix.one_mul, hs.2]
  have hWt : W * Wᴴ = t := by
    change ((U : M) * s) * ((U : M) * s)ᴴ = (U : M) * s * (U : M)ᴴ
    rw [Matrix.conjTranspose_mul, hs.1, ← Matrix.mul_assoc, Matrix.mul_assoc (U : M) s s, hs.2]
  have hW : W * s = W := by unfold W; rw [Matrix.mul_assoc, hs.2]
  have hpW : p * W = W := P.left_supported
  have hpt : p * t = t := by rw [← hWt, ← Matrix.mul_assoc, hpW]
  have hTp := subprojection_le p t hp ht hpt
  have htW : t * W = W := by rw [← hWt, Matrix.mul_assoc, hWs, hW]
  have htV : t * v = v := by
    change ((U : M) * s * (U : M)ᴴ) * v = v
    rw [← P.polar_abs]
    change ((U : M) * s * (U : M)ᴴ) * ((U : M) * CFC.abs v) = (U : M) * CFC.abs v
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U : M)ᴴ (U : M) (CFC.abs v),
      hU, Matrix.one_mul]
    exact congrArg ((U : M) * ·) P.abs_left
  obtain ⟨Z, hZ, hZp, hZt, hGram⟩ :=
    extend_partial_isometry p q s t W hp hq hs ht P.support_le hTp hWs hWt hW hDim
  refine ⟨Z, ?_, hZ, hZp, ?_⟩
  · change (1 - Zᴴ * Z).PosSemidef
    rw [hZ]
    exact hq.one_sub.posSemidef
  let Y := v - W
  let C := Z - W
  have hY : t * Y = Y := by simp only [Y, Matrix.mul_sub, htV, htW]
  have hC : Cᴴ * t = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, ht.1] using
      congrArg Matrix.conjTranspose hZt
  have hCross : rInner C Y = 0 := by
    have hEq : Cᴴ * Y = 0 := by
      calc
        _ = Cᴴ * (t * Y) := by rw [hY]
        _ = 0 := by rw [← Matrix.mul_assoc, hC, Matrix.zero_mul]
    simp only [rInner, traceInner, hEq, Matrix.trace_zero, Complex.zero_re]
  have hSum : v - Z = Y - C := by dsimp [Y, C]; abel
  have hCNorm : ‖C‖ ^ 2 = (q.rank : ℝ) - (s.rank : ℝ) := by
    rw [frobenius_sq_trace, hGram, Matrix.trace_sub, Complex.sub_re]
    exact congrArg₂ (· - ·) (rank_proj_trace q hq.1 hq.2).symm
      (rank_proj_trace s hs.1 hs.2).symm
  have hYNorm := polar_support_moment_error v p q P
  change ‖Y‖ ^ 2 ≤ ‖vᴴ * v‖ ^ 2 - 2 * ‖v‖ ^ 2 + (s.rank : ℝ) at hYNorm
  rw [hSum, norm_sub_trace, hCross, hCNorm]
  linarith only [hYNorm]

end Papers.LowTotalDegree.BCSHalting.ALTCompletedRectangularPolar
