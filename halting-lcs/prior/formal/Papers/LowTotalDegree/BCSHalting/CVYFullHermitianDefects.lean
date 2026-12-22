module

public import Papers.LowTotalDegree.BCSHalting.CVYFullCornerPolar
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold
import Mathlib.Tactic

/-! A general unitary's Hermitian part, its exact square-defect identity,
and the physical complementary cross rectangle. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullHermitianDefects

open Matrix SlofstraSixRows PolarCornerError CVYFullCornerPolar
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

def hermPart (U : unitary M) : M := (1 / 2 : ℝ) • ((U : M) + (U : M)ᴴ)

theorem hermPart_hermitian (U : unitary M) : (hermPart U).IsHermitian := by
  change (hermPart U)ᴴ = hermPart U
  simp only [hermPart, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]

theorem square_defect_identity (U : unitary M) :
    (((U : M) * (U : M) - 1)ᴴ * ((U : M) * (U : M) - 1)) =
      (4 : ℝ) • (1 - hermPart U * hermPart U) := by
  let u : M := U
  have hL : uᴴ * u = 1 := Unitary.star_mul_self_of_mem U.property
  have hR : u * uᴴ = 1 := Unitary.mul_star_self_of_mem U.property
  have hSq : (u * u)ᴴ * (u * u) = 1 := Unitary.star_mul_self_of_mem (U * U).property
  change ((u * u - 1)ᴴ * (u * u - 1)) = (4 : ℝ) • (1 - hermPart U * hermPart U)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, hSq]
  simp only [hermPart, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul]
  change 1 - uᴴ * uᴴ - (u * u - 1) =
    (4 : ℝ) • (1 - (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (u * u + uᴴ * u) +
      (1 / 2 : ℝ) • (u * uᴴ + uᴴ * uᴴ)))
  rw [hL, hR]
  module

theorem square_defect_trace (U : unitary M) :
    ‖(U : M) * (U : M) - 1‖ ^ 2 = 4 * (1 - hermPart U * hermPart U).trace.re := by
  rw [norm_sq_gram, square_defect_identity, Matrix.trace_smul, Complex.smul_re]
  rfl

theorem hermPart_square_le (U : unitary M) : (1 - hermPart U * hermPart U).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self ((U : M) * (U : M) - 1)
  rw [square_defect_identity] at h
  have hh := h.smul (show 0 ≤ (1 / 4 : ℝ) by norm_num)
  rwa [smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul] at hh

theorem complementary_leakage_equal (U : unitary M) (P : M)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    ‖P * (U : M) * (1 - P)‖ = ‖(1 - P) * (U : M) * P‖ := by
  obtain ⟨hQ, hQQ⟩ := ALTProjectionThreshold.complement_projection P hP.eq hPP
  have hQ' : (1 - P).IsHermitian := hQ
  have hcomm : (U : M) * (1 - P) - (1 - P) * (U : M) =
      -((U : M) * P - P * (U : M)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
    abel
  have h₁ := comm_sq_eq_two_leakage U P hP hPP
  have h₂ := comm_sq_eq_two_leakage U (1 - P) hQ' hQQ
  rw [hcomm, norm_neg, sub_sub_cancel] at h₂
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [h₁, h₂]

theorem hermPart_complementary_leakage (U : unitary M) (P : M)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    ‖P * hermPart U * (1 - P)‖ ^ 2 ≤ ‖(1 - P) * (U : M) * P‖ ^ 2 := by
  let Q := 1 - P
  have hQ : Qᴴ = Q := (ALTProjectionThreshold.complement_projection P hP.eq hPP).1
  have hAdj : P * (U : M)ᴴ * Q = (Q * (U : M) * P)ᴴ := by
    simp only [Matrix.conjTranspose_mul, hQ, hP.eq, Matrix.mul_assoc]
  have hCross := complementary_leakage_equal U P hP hPP
  change ‖P * hermPart U * Q‖ ^ 2 ≤ ‖Q * (U : M) * P‖ ^ 2
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  rw [hermPart, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hAdj, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  have h := norm_add_le (P * (U : M) * Q) (Q * (U : M) * P)ᴴ
  rw [Matrix.frobenius_norm_conjTranspose, hCross] at h
  linarith only [h]

end Papers.LowTotalDegree.BCSHalting.CVYFullHermitianDefects
