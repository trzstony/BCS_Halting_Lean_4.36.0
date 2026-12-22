module

public import Papers.LowTotalDegree.BCSHalting.ALTReconstructHighConstants
public import Papers.LowTotalDegree.BCSHalting.ALTCompletedRectangularPolar
import Mathlib.Tactic

/-! High-line uniqueness compares the near-zero complex trace of the
rounded product to its positive-rank Frobenius overlap. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTRectangularOverlapEvidence

open Matrix Round Finset EffectiveMatrixSOS ALTTraceCoverage ALTSpectralRankTrace
open ALTProjectionThreshold ALTReconstructHighConstants ALTOrthogonalPieces
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder InnerProductSpace

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ
local notation "VEC" => EffectiveMatrixSOS.vec

omit [DecidableEq d] in
theorem trace_inner_hs (A B : M) : (Aᴴ * B).trace = ⟪VEC A, VEC B⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, EffectiveMatrixSOS.vec,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  simp only [mul_comm]
  rfl

theorem full_trace_cauchy (A B : M) : ‖(Aᴴ * B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  rw [trace_inner_hs, ← norm_vec A, ← norm_vec B]
  exact norm_inner_le_norm _ _

theorem almost_orthogonal_trace (a b u z : M) (h : (aᴴ * b).trace = 0) :
    ‖(uᴴ * z).trace‖ ≤ ‖u - a‖ * ‖z‖ + ‖a‖ * ‖z - b‖ := by
  have he : uᴴ * z = (u - a)ᴴ * z + aᴴ * (z - b) + aᴴ * b := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  rw [he, Matrix.trace_add, Matrix.trace_add, h, add_zero]
  exact (norm_add_le _ _).trans (add_le_add (full_trace_cauchy _ _) (full_trace_cauchy _ _))

omit [DecidableEq d] in
theorem isometry_right_support (u q : M) (hq : IsProj q) (hU : uᴴ * u = q) :
    u * q = u := by
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hq.1, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ u, hU, hq.2, sub_self]

omit [DecidableEq d] in
theorem isometry_target_proj (u q : M) (hq : IsProj q) (hU : uᴴ * u = q) :
    IsProj (u * uᴴ) := by
  have hR := isometry_right_support u q hq hU
  refine ⟨by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], ?_⟩
  calc
    _ = (u * (uᴴ * u)) * uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, hR]

theorem isometry_product_overlap (p q u z : M) (hp : IsProj p) (hq : IsProj q)
    (hU : uᴴ * u = q) (hZ : zᴴ * z = q) (hpU : p * u = u) (hpZ : p * z = z) :
    2 * (q.rank : ℝ) - p.rank ≤ ‖uᴴ * z‖ ^ 2 := by
  let P := u * uᴴ
  let Q := z * zᴴ
  have hP : IsProj P := isometry_target_proj u q hq hU
  have hQ : IsProj Q := isometry_target_proj z q hq hZ
  have hpP : p * P = P := by dsimp [P]; rw [← Matrix.mul_assoc, hpU]
  have hpQ : p * Q = Q := by dsimp [Q]; rw [← Matrix.mul_assoc, hpZ]
  have hPp : P * p = P := by
    simpa only [Matrix.conjTranspose_mul, hP.1, hp.1] using congrArg Matrix.conjTranspose hpP
  have hRankP : P.rank = q.rank := by
    rw [← hU, show P = u * uᴴ from rfl, Matrix.rank_self_mul_conjTranspose,
      Matrix.rank_conjTranspose_mul_self]
  have hRankQ : Q.rank = q.rank := by
    rw [← hZ, show Q = z * zᴴ from rfl, Matrix.rank_self_mul_conjTranspose,
      Matrix.rank_conjTranspose_mul_self]
  have hMass := subprojection_overlap p P Q hp hP hQ (subprojection_le p Q hp hQ hpQ) hPp
  rw [hRankP, hRankQ, ← two_mul] at hMass
  refine hMass.trans_eq ?_
  rw [traceR, frobenius_sq_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  unfold P Q
  rw [← Matrix.mul_assoc (zᴴ * u) uᴴ z, Matrix.mul_assoc zᴴ u uᴴ,
    Matrix.mul_assoc zᴴ (u * uᴴ) z, Matrix.trace_mul_comm zᴴ,
    Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

end Papers.LowTotalDegree.BCSHalting.ALTRectangularOverlapEvidence
