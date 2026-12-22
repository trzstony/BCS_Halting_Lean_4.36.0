module

public import Papers.LowTotalDegree.BCSHalting.ALTActualHighBridge
public import Papers.LowTotalDegree.BCSHalting.ALTClassFrames
public import Papers.LowTotalDegree.BCSHalting.ALTReconstructTrim
import Mathlib.Tactic

/-! A bridge from the least-rank member is an isometry on its entire
corner. Transport a single frame through these bridges. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTMinimumBridgeFrame

open Matrix Round ALTRectangularPartialBridge ALTDiagonalPowerDecay ALTReconstructTrim
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

omit [DecidableEq d] in
theorem eq_of_supported_same_rank (P Q : M) (hP : IsProj P) (hQ : IsProj Q)
    (hPQ : P * Q = Q) (hRank : P.rank = Q.rank) : Q = P := by
  classical
  have hQP : Q * P = Q := by
    simpa only [Matrix.conjTranspose_mul, hP.1, hQ.1] using congrArg Matrix.conjTranspose hPQ
  have hDiff : IsProj (P - Q) := by
    constructor
    · rw [Matrix.conjTranspose_sub, hP.1, hQ.1]
    · simp only [Matrix.sub_mul, Matrix.mul_sub, hP.2, hQ.2, hPQ, hQP, sub_self, sub_zero]
  have hzero : ‖P - Q‖ ^ 2 = 0 := by
    rw [norm_sq_proj _ hDiff, Matrix.trace_sub, trace_rank_of_proj P hP,
      trace_rank_of_proj Q hQ, hRank, sub_self, Complex.zero_re]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm

omit [DecidableEq d] in
theorem Bridge.initial_eq_of_minimum {P Q : M} (B : Bridge P Q) (hQ : IsProj Q)
    (hRank : Q.rank ≤ P.rank) : B.valᴴ * B.val = Q := by
  apply eq_of_supported_same_rank Q _ hQ B.initial (B.left_initial hQ)
  rw [B.initial_rank, min_eq_right hRank]

def transportFrame {P Q : M} (B : Bridge P Q) (J : Matrix d (Fin Q.rank) ℂ) :
    Matrix d (Fin Q.rank) ℂ := B.val * J

omit [DecidableEq d] in
theorem left_transportFrame {P Q : M} (B : Bridge P Q) (J : Matrix d (Fin Q.rank) ℂ) :
    P * transportFrame B J = transportFrame B J := by
  rw [transportFrame, ← Matrix.mul_assoc, B.left]

omit [DecidableEq d] in
theorem gram_transportFrame {P Q : M} (B : Bridge P Q) (hQ : IsProj Q)
    (hRank : Q.rank ≤ P.rank) (J : Matrix d (Fin Q.rank) ℂ)
    (hJ : Jᴴ * J = 1) (hJJ : J * Jᴴ = Q) :
    (transportFrame B J)ᴴ * transportFrame B J = 1 := by
  have hQJ : Q * J = J := calc
    _ = (J * Jᴴ) * J := congrArg (fun W : M => W * J) hJJ.symm
    _ = _ := by rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
  rw [transportFrame, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc B.valᴴ B.val J, Bridge.initial_eq_of_minimum B hQ hRank, hQJ, hJ]

omit [DecidableEq d] in
theorem units_transportFrame {P P' Q : M} (B : Bridge P Q) (B' : Bridge P' Q)
    (J : Matrix d (Fin Q.rank) ℂ) (hJJ : J * Jᴴ = Q) :
    transportFrame B J * (transportFrame B' J)ᴴ = B.val * (B'.val)ᴴ := by
  rw [transportFrame, transportFrame, Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc _ Jᴴ, Matrix.mul_assoc B.val J Jᴴ, hJJ, B.right]

end Papers.LowTotalDegree.BCSHalting.ALTMinimumBridgeFrame
