module

public import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationTransport
import Mathlib.Tactic

/-! Identify the transported class expectation by trace orthogonality. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTClassProjection

open Matrix CenterRankExpectation CenterRankClassAlgebra
open scoped ComplexOrder

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable (n r : J → ℕ) [∀ j, NeZero (r j)]
local notation "D" => Matrix (Σ j, Fin (n j) × Fin (r j)) (Σ j, Fin (n j) × Fin (r j)) ℂ
local notation "M" => Matrix I I ℂ

theorem ambient_eq_of_trace (e : D ≃⋆ₐ[ℂ] M) (X Z : M) (hZ : Z ∈ rankAlgebra n r e)
    (h : ∀ Y ∈ rankAlgebra n r e, (Yᴴ * (X - Z)).trace = 0) :
    ambient n r e X = Z := by
  let S := rankAlgebra n r e
  let W := ambient n r e X - Z
  have hW : W ∈ S := S.sub_mem (ambient_mem n r e X) hZ
  have htr : (Wᴴ * W).trace = 0 := by
    have hsplit : W = (X - Z) - (X - ambient n r e X) := by
      dsimp only [W]
      abel
    conv_lhs =>
      enter [1, 2]
      rw [hsplit]
    rw [
      Matrix.mul_sub, Matrix.trace_sub, h _ hW, ambient_orthogonal n r e X _ hW, sub_zero]
  have hw : W = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr
  exact sub_eq_zero.mp hw

theorem eq_zero_of_trace (e : D ≃⋆ₐ[ℂ] M) (X : M)
    (h : ∀ Y ∈ rankAlgebra n r e, (Yᴴ * X).trace = 0) :
    ambient n r e X = 0 :=
  ambient_eq_of_trace n r e X 0 (rankAlgebra n r e).zero_mem
    (by simpa only [sub_zero])

theorem eq_single_of_trace (e : D ≃⋆ₐ[ℂ] M) (X W : M) (hW : W ∈ rankAlgebra n r e)
    (hWne : (Wᴴ * W).trace ≠ 0)
    (h : ∀ Y ∈ rankAlgebra n r e,
      (Yᴴ * X).trace * (Wᴴ * W).trace = (Wᴴ * X).trace * (Yᴴ * W).trace) :
    ambient n r e X = ((Wᴴ * X).trace / (Wᴴ * W).trace) • W := by
  let c : ℂ := (Wᴴ * X).trace / (Wᴴ * W).trace
  refine ambient_eq_of_trace n r e X (c • W) ?_ ?_
  · simpa only [Algebra.smul_def] using
      (rankAlgebra n r e).mul_mem ((rankAlgebra n r e).algebraMap_mem c) hW
  · intro Y hY
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_eq_zero]
    dsimp only [c]
    rw [div_mul_eq_mul_div, eq_div_iff hWne]
    exact h Y hY

end Papers.LowTotalDegree.BCSHalting.ALTClassProjection
