module
public import Papers.LowTotalDegree.BCSHalting.ALTAssemblyFrames
import Mathlib.Tactic

/-! A two-sided rectangular unitary frame implements an exact change
of coordinates, with no choice of a cardinality equivalence. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTFullFrameTransport

open Matrix
open scoped Matrix.Norms.Frobenius

variable {d I : Type} [Fintype d] [DecidableEq d] [Fintype I] [DecidableEq I]
local notation "M" => Matrix d d ℂ
local notation "A" => Matrix I I ℂ

omit [DecidableEq d] in
theorem conjugation_mul (W : Matrix d I ℂ) (hg : Wᴴ * W = 1) (X Y : A) :
    W * (X * Y) * Wᴴ = (W * X * Wᴴ) * (W * Y * Wᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ W, hg, Matrix.one_mul]

def changeFrame (W : Matrix d I ℂ) (hg : Wᴴ * W = 1) (hc : W * Wᴴ = 1) :
    A ≃⋆ₐ[ℂ] M where
  toFun X := W * X * Wᴴ
  invFun Y := Wᴴ * Y * W
  left_inv X := by
    change Wᴴ * (W * X * Wᴴ) * W = X
    calc
      _ = (Wᴴ * W) * X * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg, Matrix.one_mul, Matrix.mul_one]
  right_inv X := by
    change W * (Wᴴ * X * W) * Wᴴ = X
    calc
      _ = (W * Wᴴ) * X * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc, Matrix.one_mul, Matrix.mul_one]
  map_mul' X Y := conjugation_mul W hg X Y
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  map_star' X := by
    simp only [star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]

theorem changeFrame_apply (W : Matrix d I ℂ) (hg : Wᴴ * W = 1) (hc : W * Wᴴ = 1) (X : A) :
    changeFrame W hg hc X = W * X * Wᴴ := rfl

end Papers.LowTotalDegree.BCSHalting.ALTFullFrameTransport
