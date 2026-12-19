module

public import Papers.LowTotalDegree.BCSHalting.ALTRectangularOverlapEvidence
import Mathlib.Tactic

/-! Exact finite partial isometries between arbitrary physical blocks,
and the product-mass estimate at their shared middle block. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTRectangularPartialBridge

open Matrix Round ALTRectangularOverlapEvidence ALTReconstructHighConstants
open ALTProjectionThreshold ALTTraceCoverage ALTOrthogonalPieces
open ALTSignedMatrixFamily ALTContractionLift
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

structure Bridge (p q : M) where
  val : M
  left : p * val = val
  right : val * q = val
  initial : IsProj (valᴴ * val)
  final : IsProj (val * valᴴ)
  initial_rank : (valᴴ * val).rank = min p.rank q.rank
  final_rank : (val * valᴴ).rank = min p.rank q.rank

def Bridge.adjoint {p q : M} (hp : IsProj p) (hq : IsProj q) (B : Bridge p q) :
    Bridge q p := by
  refine ⟨B.valᴴ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_mul, hq.1] using congrArg Matrix.conjTranspose B.right
  · simpa only [Matrix.conjTranspose_mul, hp.1] using congrArg Matrix.conjTranspose B.left
  · simpa only [Matrix.conjTranspose_conjTranspose] using B.final
  · simpa only [Matrix.conjTranspose_conjTranspose] using B.initial
  · simpa only [Matrix.conjTranspose_conjTranspose, min_comm] using B.final_rank
  · simpa only [Matrix.conjTranspose_conjTranspose, min_comm] using B.initial_rank

def from_right_isometry (p q u : M) (hq : IsProj q)
    (hL : p * u = u) (hU : uᴴ * u = q) (hDim : q.rank ≤ p.rank) : Bridge p q := by
  refine ⟨u, hL, isometry_right_support u q hq hU, by rw [hU]; exact hq,
    isometry_target_proj u q hq hU,
    ?_, ?_⟩
  · rw [hU, min_eq_right hDim]
  · rw [Matrix.rank_self_mul_conjTranspose, min_eq_right hDim, ← hU,
      Matrix.rank_conjTranspose_mul_self]

theorem Bridge.contraction {p q : M} (B : Bridge p q) : Contraction B.val :=
  B.initial.one_sub.posSemidef

omit [DecidableEq d] in
theorem Bridge.left_initial {p q : M} (hq : IsProj q) (B : Bridge p q) :
    q * (B.valᴴ * B.val) = B.valᴴ * B.val := by
  have h : q * B.valᴴ = B.valᴴ := by
    simpa only [Matrix.conjTranspose_mul, hq.1] using congrArg Matrix.conjTranspose B.right
  rw [← Matrix.mul_assoc, h]

omit [DecidableEq d] in
theorem Bridge.right_initial {p q : M} (B : Bridge p q) :
    (B.valᴴ * B.val) * q = B.valᴴ * B.val := by rw [Matrix.mul_assoc, B.right]

omit [DecidableEq d] in
theorem Bridge.left_final {p q : M} (B : Bridge p q) :
    p * (B.val * B.valᴴ) = B.val * B.valᴴ := by rw [← Matrix.mul_assoc, B.left]

theorem bridge_product_overlap (p q r : M) (hq : IsProj q)
    (A : Bridge p q) (B : Bridge q r) :
    ((min p.rank q.rank : ℕ) : ℝ) + ((min q.rank r.rank : ℕ) : ℝ) - q.rank ≤
      ‖A.val * B.val‖ ^ 2 := by
  let P := A.valᴴ * A.val
  let Q := B.val * B.valᴴ
  have h := subprojection_overlap q P Q hq A.initial B.final
    (subprojection_le q Q hq B.final B.left_final) A.right_initial
  change (P.rank : ℝ) + Q.rank - q.rank ≤ traceR (P * Q) at h
  rw [show P.rank = min p.rank q.rank from A.initial_rank,
    show Q.rank = min q.rank r.rank from B.final_rank] at h
  refine h.trans_eq ?_
  rw [traceR, frobenius_sq_trace, Matrix.conjTranspose_mul]
  unfold P Q
  rw [Matrix.mul_assoc B.valᴴ, ← Matrix.mul_assoc A.valᴴ A.val B.val,
    Matrix.trace_mul_comm B.valᴴ, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

end Papers.LowTotalDegree.BCSHalting.ALTRectangularPartialBridge
