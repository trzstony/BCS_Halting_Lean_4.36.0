module

public import Papers.LowTotalDegree.BCSHalting.ALTLineOverlapFormula
public import Papers.LowTotalDegree.BCSHalting.ALTMatrixNormalLine
public import Papers.LowTotalDegree.BCSHalting.ALTActualDiagonalDefect
public import Papers.LowTotalDegree.BCSHalting.ALTBoundedScalarPinch
import Mathlib.Tactic

/-! Exact diagonal line comparison between the original block projection
and its trimmed common-rank subprojection. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualDiagonalTrim

open Matrix Round ALTMatrixHilbert ALTMatrixNormalLine ALTLineOverlapFormula
open ALTPhaseFreeLineReplacement ALTActualDiagonalDefect ALTFiniteExpandingPartition
open ALTMatrixSmoothing ALTBoundedScalarPinch ALTDiagonalPowerDecay
open scoped InnerProductSpace Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

omit [DecidableEq d] in
theorem projected_line_overlap_sq (p q : M) (hp : IsProj p) (hq : IsProj q)
    (hpq : p * q = q) (hpn : p ≠ 0) (hqn : q ≠ 0) :
    ‖((normed p)ᴴ * normed q).trace‖ ^ 2 = (q.rank : ℝ) / (p.rank : ℝ) := by
  classical
  have hp' : 0 < ‖p‖ := norm_pos_iff.mpr hpn
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hqn
  have hStar : star (((‖p‖ : ℝ) : ℂ)⁻¹) = ((‖p‖ : ℂ)⁻¹) := by simp
  simp only [normed, Matrix.conjTranspose_smul, hStar, hp.1, Matrix.smul_mul,
    Matrix.mul_smul, hpq, Matrix.trace_smul, smul_eq_mul, trace_rank_of_proj q hq,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp'.le,
    abs_of_nonneg hq'.le, Complex.norm_natCast]
  rw [← norm_proj_sq q hq, ← norm_proj_sq p hp]
  field_simp

theorem matrix_trim_line_distance (p q X : M) (hp : IsProj p) (hq : IsProj q)
    (hpq : p * q = q) (hpn : p ≠ 0) (hqn : q ≠ 0) :
    ‖((pᴴ * X).trace / (pᴴ * p).trace) • p -
        ((qᴴ * X).trace / (qᴴ * q).trace) • q‖ ≤
      √(1 - (q.rank : ℝ) / (p.rank : ℝ)) * ‖X‖ := by
  let u := coord (normed p)
  let v := coord (normed q)
  have hu : ‖u‖ = 1 := (norm_coord _).trans (normed_unit p hpn)
  have hv : ‖v‖ = 1 := (norm_coord _).trans (normed_unit q hqn)
  have hAngle := line_difference_overlap u v hu hv
  change ‖line u - line v‖ = √(1 - ‖⟪coord (normed p), coord (normed q)⟫_ℂ‖ ^ 2) at hAngle
  rw [inner_coord, projected_line_overlap_sq p q hp hq hpq hpn hqn] at hAngle
  have h := (line u - line v).le_opNorm (coord X)
  change ‖⟪coord (normed p), coord X⟫_ℂ • coord (normed p) -
    ⟪coord (normed q), coord X⟫_ℂ • coord (normed q)‖ ≤ ‖line u - line v‖ * ‖coord X‖ at h
  rw [hAngle, inner_coord, inner_coord, ← map_smul, ← map_smul, ← map_sub,
    norm_coord, norm_coord, normed_line, normed_line] at h
  exact h

variable {k : Type} [Nonempty d] [Fintype k] [Nonempty k]

theorem actual_diagonal_trim (U : k → unitary M) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (N : ℕ) (i : Fin D.kept ⊕ Fin D.discarded)
    (hi : D.block i ≠ 0) (q X : M) (hq : IsProj q) (hqn : q ≠ 0) (hpq : D.block i * q = q)
    (hL : D.block i * X = X) (hR : X * D.block i = X) :
    ‖(transition D.units ^ N) X - ((qᴴ * X).trace / (qᴴ * q).trace) • q‖ ≤
      (Real.sqrt ((1 - gap) ^ N) + √(1 - (q.rank : ℝ) / ((D.block i).rank : ℝ))) * ‖X‖ := by
  let p := D.block i
  let P := (X.trace / p.rank) • p
  let Q := ((qᴴ * X).trace / (qᴴ * q).trace) • q
  let T := (transition D.units ^ N) X
  have hp := D.block_projection i
  have hP : ((pᴴ * X).trace / (pᴴ * p).trace) • p = P := by
    rw [hp.1, hL, hp.2, trace_rank_of_proj p hp]
  have hLine := matrix_trim_line_distance p q X hp hq hpq hi hqn
  rw [hP] at hLine
  have hScalar : ‖T - P‖ ≤ Real.sqrt ((1 - gap) ^ N) * ‖X‖ :=
    scalar_operator_decay U gap edit hgap D i hi X hL hR N
  change ‖T - Q‖ ≤ (Real.sqrt ((1 - gap) ^ N) + √(1 - (q.rank : ℝ) / (p.rank : ℝ))) * ‖X‖
  rw [add_mul]
  have hTri : ‖T - Q‖ ≤ ‖T - P‖ + ‖P - Q‖ := by
    rw [show T - Q = (T - P) + (P - Q) by abel]
    exact norm_add_le _ _
  exact hTri.trans (add_le_add hScalar hLine)

end Papers.LowTotalDegree.BCSHalting.ALTActualDiagonalTrim
