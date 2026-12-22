module

public import Papers.LowTotalDegree.Filter
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic

/-!
# The coefficient matrix of the residual vector

The norm bound in the "Residual vector" paragraph of section 5 of
`revised/tensor-stability.tex`. This uses operator monotonicity of the square root and
does not commute the original and retained coefficient matrices.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Filter

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L]

/-- The coefficient matrix of the retained part. -/
noncomputable def retained (X : Matrix n n ℂ) (F : L → Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt (∑ P, X * F P * X)

/-- The squared retained coefficient matrix is bounded by the squared initial one. -/
lemma retained_square_le {X : Matrix n n ℂ} (hX : X.PosSemidef)
    {F : L → Matrix n n ℂ} (hF : IsSub F) :
    (retained X F * retained X F ≤ X * X) ∧
      retained X F * retained X F = ∑ P, X * F P * X := by
  have hh := hX.isHermitian.eq
  have hp : (∑ P, X * F P * X).PosSemidef := by
    exact posSemidef_sum _ fun P _ => by
      simpa only [hh] using (hF.1 P).mul_mul_conjTranspose_same X
  have hY : retained X F * retained X F = ∑ P, X * F P * X := Merge.sqrt_sq hp
  refine ⟨?_, hY⟩
  rw [hY, ← Matrix.sum_mul, ← Matrix.mul_sum]
  exact Matrix.le_iff.mpr (by
    have hi := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hF.2)).mul_mul_conjTranspose_same X
    simpa only [hh, Matrix.mul_sub, Matrix.sub_mul, mul_one] using hi)

/-- For `Y = (∑P XFₚX)^(1/2)` and `D = X − Y`, `D` is positive with
`tr D² ≤ h(F)`, even when `X` and `Y` do not commute. -/
theorem residual_pos_and_norm_le {X : Matrix n n ℂ} (hX : X.PosSemidef)
    {F : L → Matrix n n ℂ} (hF : IsSub F) :
    let Y := retained X F
    let D := X - Y
    D.PosSemidef ∧ (D * D).trace.re ≤ hMiss X F := by
  let Y := retained X F
  let D := X - Y
  change D.PosSemidef ∧ _ ≤ _
  have hY : Y.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  obtain ⟨hle, heq⟩ := retained_square_le hX hF
  have hYle : Y ≤ X := by
    have hs := CFC.sqrt_le_sqrt (Y * Y) (X * X) hle
    rwa [CFC.sqrt_mul_self Y hY.nonneg, CFC.sqrt_mul_self X hX.nonneg] at hs
  have hD : D.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hYle)
  refine ⟨hD, ?_⟩
  have hTrace : 0 ≤ (Y * D).trace.re := Comparison.re_trace_mul_nonneg hY hD
  have hExpand : X * X = Y * Y + Y * D + D * Y + D * D := by
    dsimp only [D]
    noncomm_ring
  have hMiss : hMiss X F = (X * X).trace.re - (Y * Y).trace.re := by
    rw [Filter.hMiss, heq, Matrix.trace_sum, Complex.re_sum]
  rw [hMiss, hExpand, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_comm D Y]
  simp only [Complex.add_re]
  linarith

end Papers.LowTotalDegree.Filter
