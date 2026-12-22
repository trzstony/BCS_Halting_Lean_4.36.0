module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventDissipation
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionTrace
public import Papers.LowTotalDegree.BCSHalting.ALTTraceCoverage
import Mathlib.Tactic

/-! A direct trace proof of the Hilbert--Schmidt estimate for partial polar
factors. The initial projections may be different, including singular ones. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTPartialPolarLipschitz

open Matrix ALTTraceCoverage ALTProjectionThreshold ALTResolventDissipation
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

def crossLoss (J K : Mat) : Mat := 1 - (1 / 2 : ℝ) • (Jᴴ * K + Kᴴ * J)

theorem crossLoss_pos (J K : Mat) (hJ : (1 - Jᴴ * J).PosSemidef)
    (hK : (1 - Kᴴ * K).PosSemidef) : (crossLoss J K).PosSemidef := by
  have h : crossLoss J K = (1 / 2 : ℝ) •
      ((J - K)ᴴ * (J - K) + (1 - Jᴴ * J) + (1 - Kᴴ * K)) := by
    unfold crossLoss
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, smul_sub, smul_add]
    module
  rw [h]
  exact (((Matrix.posSemidef_conjTranspose_mul_self _).add hJ).add hK).smul (by norm_num)

omit [DecidableEq n] in
theorem traceR_cross_adjoint (M J K : Mat) (hM : Mᴴ = M) :
    traceR (M * (Jᴴ * K)) = traceR (M * (Kᴴ * J)) := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (M * (Jᴴ * K)))
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM, Complex.star_def,
    Complex.conj_re] at h
  change traceR ((Kᴴ * J) * M) = traceR (M * (Jᴴ * K)) at h
  rwa [show traceR ((Kᴴ * J) * M) = traceR (M * (Kᴴ * J)) from
    congrArg Complex.re (Matrix.trace_mul_comm _ _), eq_comm] at h

theorem traceR_crossLoss (M J K : Mat) (hM : Mᴴ = M) :
    traceR (M * crossLoss J K) = traceR M - traceR (M * (Kᴴ * J)) := by
  unfold crossLoss
  simp only [Matrix.mul_sub, Matrix.mul_one, mul_smul_comm, Matrix.mul_add, traceR,
    Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re]
  have h := traceR_cross_adjoint M J K hM
  unfold traceR at h
  simp only [smul_eq_mul]
  linarith

theorem traceR_polar_term (M J K : Mat) (hM : Mᴴ = M) (hJM : (Jᴴ * J) * M = M) :
    traceR ((J - K)ᴴ * (J * M)) = traceR (crossLoss J K * M) := by
  rw [show traceR (crossLoss J K * M) = traceR (M * crossLoss J K) from
    congrArg Complex.re (Matrix.trace_mul_comm _ _), traceR_crossLoss M J K hM]
  simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hJM]
  unfold traceR
  rw [Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm (Kᴴ * J) M, Matrix.mul_assoc M]

theorem crossLoss_swap (J K : Mat) : crossLoss K J = crossLoss J K := by
  unfold crossLoss
  rw [add_comm (Kᴴ * J)]

theorem traceR_initial_sum (J K : Mat) (hJ : J * (Jᴴ * J) = J) (hK : K * (Kᴴ * K) = K) :
    traceR (crossLoss J K * (Jᴴ * J)) +
    traceR (crossLoss J K * (Kᴴ * K)) = ‖J - K‖ ^ 2 := by
  have hJh : (Jᴴ * J)ᴴ = Jᴴ * J :=
    (Matrix.posSemidef_conjTranspose_mul_self J).isHermitian.eq
  have hKh : (Kᴴ * K)ᴴ = Kᴴ * K :=
    (Matrix.posSemidef_conjTranspose_mul_self K).isHermitian.eq
  have hJ' : (Jᴴ * J) * (Jᴴ * J) = Jᴴ * J := by rw [Matrix.mul_assoc, hJ]
  have hK' : (Kᴴ * K) * (Kᴴ * K) = Kᴴ * K := by rw [Matrix.mul_assoc, hK]
  rw [← traceR_polar_term _ J K hJh hJ',
    ← crossLoss_swap J K, ← traceR_polar_term _ K J hKh hK', hJ, hK,
    frobenius_sq_trace]
  change _ = traceR ((J - K)ᴴ * (J - K))
  simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, traceR, Matrix.trace_sub,
    Complex.sub_re]
  ring

theorem partial_polar_lipschitz (J K M N : Mat) (b : ℝ)
    (hJ : J * (Jᴴ * J) = J) (hK : K * (Kᴴ * K) = K)
    (hJc : (1 - Jᴴ * J).PosSemidef) (hKc : (1 - Kᴴ * K).PosSemidef)
    (hM : Mᴴ = M) (hN : Nᴴ = N)
    (hJM : (Jᴴ * J) * M = M) (hKN : (Kᴴ * K) * N = N)
    (hMb : b • (Jᴴ * J) ≤ M) (hNb : b • (Kᴴ * K) ≤ N) :
    b * ‖J - K‖ ≤ ‖J * M - K * N‖ := by
  let C := crossLoss J K
  have hC : C.PosSemidef := crossLoss_pos J K hJc hKc
  have h1 := traceR_left_mono C _ M hC hMb
  have h2 := traceR_left_mono C _ N hC hNb
  simp only [mul_smul_comm, traceR, Matrix.trace_smul, Complex.smul_re] at h1 h2
  change b * traceR (C * (Jᴴ * J)) ≤ traceR (C * M) at h1
  change b * traceR (C * (Kᴴ * K)) ≤ traceR (C * N) at h2
  have hnum := add_le_add h1 h2
  dsimp only [C] at hnum
  rw [← mul_add, traceR_initial_sum J K hJ hK, ← traceR_polar_term M J K hM hJM,
    ← crossLoss_swap J K, ← traceR_polar_term N K J hN hKN] at hnum
  have hh :
      traceR ((J - K)ᴴ * (J * M)) + traceR ((K - J)ᴴ * (K * N)) =
        traceR ((J - K)ᴴ * (J * M - K * N)) := by
    rw [show K - J = -(J - K) by abel, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_sub]
    simp only [traceR, Matrix.trace_sub, Matrix.trace_neg, Complex.sub_re, Complex.neg_re]
    ring
  rw [hh] at hnum
  have hh' := hnum.trans ((le_abs_self _).trans (trace_cauchy (J - K) (J * M - K * N)))
  by_cases h : J = K
  · simp [h]
  · have hp : 0 < ‖J - K‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hh']

end Papers.LowTotalDegree.BCSHalting.ALTPartialPolarLipschitz
