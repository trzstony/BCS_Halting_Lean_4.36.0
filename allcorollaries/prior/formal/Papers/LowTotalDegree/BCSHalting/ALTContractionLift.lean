module

public import Papers.LowTotalDegree.BCSHalting.ALTMatrixSmoothing
public import Papers.LowTotalDegree.BCSHalting.TracialBoundedClosure
public import PaperLib.Analysis.Matrix.UnitaryPolar
import Mathlib.Tactic

/-! Coordinate matrix contractions define actual bounded tracial sequences.
The right multiplier bound follows from unitary polar decomposition. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTContractionLift

open Matrix ALTMaximalBadFamily ALTSignedMatrixFamily ALTMatrixSmoothing
open TracialMatrixQuotient TracialBoundedClosure EffectiveConjugationError
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

theorem opposite_contraction (X : ALTMaximalBadFamily.M n) (hX : Contraction X) :
    (1 - X * Xᴴ).PosSemidef := by
  obtain ⟨u, he, _, _, _⟩ := Matrix.exists_unitary_polar_package X
  let C := CFC.abs X
  have hc : Cᴴ = C := (Matrix.isHermitian_abs X).eq
  have hu : (u : Matrix n n ℂ)ᴴ * (u : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self u
  have he' : (u : Matrix n n ℂ) * C = X := he
  have hXX : conjMap u (Xᴴ * X) = X * Xᴴ := by
    rw [← he', conjMap_apply, Matrix.conjTranspose_mul, hc]
    have hGram : C * (u : Matrix n n ℂ)ᴴ * ((u : Matrix n n ℂ) * C) = C * C := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc ((u : Matrix n n ℂ)ᴴ)
        (u : Matrix n n ℂ) C, hu, Matrix.one_mul]
    rw [hGram]
    simp only [Matrix.mul_assoc]
  have hh := conjMap_pos u (1 - Xᴴ * X) hX
  rw [map_sub, hXX, show conjMap u 1 = 1 from (ALTHermitianCoarea.basis u).map_one] at hh
  exact hh

def boundedLift (dim : ℕ → ℕ)
    (X : (i : ℕ) → {X : TracialMatrixQuotient.M dim i // Contraction X}) : BSeq dim := by
  refine ⟨fun i => (X i).1, ⟨1, zero_le_one, fun i A => ⟨?_, ?_⟩⟩⟩
  · simpa only [one_mul] using left_contraction (X i).1 A (X i).2
  · simpa only [one_mul] using
      right_contraction (X i).1 A (opposite_contraction (X i).1 (X i).2)

end Papers.LowTotalDegree.BCSHalting.ALTContractionLift
