module

public import Papers.LowTotalDegree.BCSHalting.ALTActualBadEigen
import Mathlib.Tactic

/-! The bad-edge witness on all physical rectangles. Orient the
eigenmatrix toward its larger-rank support using exact adjoint covariance,
and transpose the supported contraction back for matching if needed. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualAllBadEdges

open Matrix Round ALTFiniteExpandingPartition ALTActualBadEigen
open ALTMatrixSmoothing ALTContractionLift ALTSignedMatrixFamily
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty k] [Nonempty d]
local notation "M" => Matrix d d ℂ

omit [Nonempty d] [Nonempty k] in
theorem transition_adj (U : k → unitary M) (X : M) :
    transition U Xᴴ = (transition U X)ᴴ := by
  have h (u : unitary M) : conjMap u Xᴴ = (conjMap u X)ᴴ := by
    simp only [conjMap_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  simp only [transition_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, star_trivial, h]

omit [Nonempty d] [Nonempty k] in
theorem power_adj (U : k → unitary M) (N : ℕ) (X : M) :
    (transition U ^ N) Xᴴ = ((transition U ^ N) X)ᴴ := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ', mul_apply_eq_comp, ih, transition_adj, mul_apply_eq_comp]

theorem actual_bad_eigen_both_orientations (U : k → unitary M) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (i j : Fin D.kept ⊕ Fin D.discarded)
    (hi : D.block i ≠ 0) (hj : D.block j ≠ 0) (N : ℕ)
    (v : M) (hv : v ≠ 0) (hl : D.block i * v = v) (hr : v * D.block j = v)
    (hNorm : ‖v‖ ^ 2 = ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ))
    (lam ρ : ℝ) (hρ : 0 < ρ) (hLam : ρ ≤ |lam|) (hOne : ρ ≤ 1 - lam)
    (hHalf : lam ^ 2 / 2 ≤ lam ^ 2 - Real.sqrt ((1 - gap) ^ N))
    (hEig : (transition D.units ^ N) v = lam • v) :
    ∃ B : M, Contraction B ∧ D.block i * B = B ∧ B * D.block j = B ∧
      ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ) * ρ ^ 6 / 32 ≤
        ‖(transition D.units ^ N) ((transition D.units ^ N) B) - (transition D.units ^ N) B‖ ^ 2 :=
      by
  by_cases h : (D.block i).rank ≤ (D.block j).rank
  · rw [max_eq_right h] at hNorm ⊢
    exact actual_bad_eigen_witness U gap edit hgap D i j hj N v hv hl hr hNorm
      lam ρ hρ hLam hOne hHalf hEig
  · have h' := (lt_of_not_ge h).le
    rw [max_eq_left h'] at hNorm ⊢
    have hv' : vᴴ ≠ 0 := fun h₀ => hv (by simpa using congrArg Matrix.conjTranspose h₀)
    have hl' : D.block j * vᴴ = vᴴ := by
      simpa only [Matrix.conjTranspose_mul, (D.block_projection j).1] using
        congrArg Matrix.conjTranspose hr
    have hr' : vᴴ * D.block i = vᴴ := by
      simpa only [Matrix.conjTranspose_mul, (D.block_projection i).1] using
        congrArg Matrix.conjTranspose hl
    have hNorm' : ‖vᴴ‖ ^ 2 = ((D.block i).rank : ℝ) := by
      simpa only [Matrix.frobenius_norm_conjTranspose] using hNorm
    have hEig' : (transition D.units ^ N) vᴴ = lam • vᴴ := by
      rw [power_adj, hEig, Matrix.conjTranspose_smul, star_trivial]
    obtain ⟨B, hC, hBL, hBR, hErr⟩ := actual_bad_eigen_witness U gap edit hgap
      D j i hi N vᴴ hv' hl' hr' hNorm' lam ρ hρ hLam hOne hHalf hEig'
    refine ⟨Bᴴ, ?_, ?_, ?_, ?_⟩
    · simpa [Contraction] using opposite_contraction B hC
    · simpa only [Matrix.conjTranspose_mul, (D.block_projection i).1] using
        congrArg Matrix.conjTranspose hBR
    · simpa only [Matrix.conjTranspose_mul, (D.block_projection j).1] using
        congrArg Matrix.conjTranspose hBL
    · rw [power_adj, power_adj, ← Matrix.conjTranspose_sub, Matrix.frobenius_norm_conjTranspose]
      exact hErr

end Papers.LowTotalDegree.BCSHalting.ALTActualAllBadEdges
