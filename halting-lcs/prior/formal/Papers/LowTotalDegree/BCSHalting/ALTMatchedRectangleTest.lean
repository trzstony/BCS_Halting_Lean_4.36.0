module

public import Papers.LowTotalDegree.BCSHalting.ALTContractionLift
public import Papers.LowTotalDegree.BCSHalting.ALTReconstructMatching
public import Papers.LowTotalDegree.BCSHalting.ALTGreedyReducing
public import Papers.LowTotalDegree.BCSHalting.UniformWordProjections
import Mathlib.Tactic

/-! The sum of the matched rectangular witnesses is a single contraction,
without any bound on the growing matching size. Orthogonality gives the
exact Frobenius square of its blockwise defects. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTMatchedRectangleTest

open Matrix Finset UniformWordProjections ALTGreedyReducing
open ALTReconstructMatching ALTContractionLift ALTSignedMatrixFamily
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {d J E : Type} [Fintype d] [DecidableEq d] [Fintype J] [Fintype E]
local notation "M" => Matrix d d ℂ

omit [Fintype E] in
theorem left_supported_orthogonal {P : J → M} (hP : Partition P)
    (left : E → J) (hLeft : Function.Injective left) (X : E → M)
    (hL : ∀ e, P (left e) * X e = X e) :
    ∀ e f, e ≠ f → (X e)ᴴ * X f = 0 := by
  intro e f hef
  have he : (X e)ᴴ * P (left e) = (X e)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, (hP.pos (left e)).isHermitian.eq] using
      congrArg Matrix.conjTranspose (hL e)
  calc
    (X e)ᴴ * X f = ((X e)ᴴ * P (left e)) * (P (left f) * X f) := by rw [he, hL]
    _ = (X e)ᴴ * (P (left e) * P (left f)) * X f := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hP.orth _ _ (fun h => hef (hLeft h)), Matrix.mul_zero, Matrix.zero_mul]

theorem supported_gram {P : J → M} (hP : Partition P) (j : J)
    (X : M) (hX : Contraction X) (hR : X * P j = X) : Xᴴ * X ≤ P j := by
  have hH := (hP.pos j).isHermitian.eq
  have hR' : P j * Xᴴ = Xᴴ := by
    simpa only [Matrix.conjTranspose_mul, hH] using congrArg Matrix.conjTranspose hR
  apply Matrix.le_iff.mpr
  have h := hX.conjTranspose_mul_mul_same (P j)
  rw [hH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP.idem,
    ← Matrix.mul_assoc (P j) Xᴴ X, hR', Matrix.mul_assoc, hR] at h
  exact h

theorem rectangle_sum_contracts {P : J → M} (hP : Partition P)
    (left right : E → J) (hLeft : Function.Injective left) (hRight : Function.Injective right)
    (X : E → M) (hX : ∀ e, Contraction (X e))
    (hL : ∀ e, P (left e) * X e = X e) (hR : ∀ e, X e * P (right e) = X e) :
    Contraction (∑ e, X e) := by
  classical
  have hOr := left_supported_orthogonal hP left hLeft X hL
  have he : (∑ e, X e)ᴴ * (∑ e, X e) = ∑ e, (X e)ᴴ * X e := by
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
    intro f _ hfe
    exact hOr e f hfe.symm
  apply Matrix.le_iff.mp
  rw [he]
  calc
    _ ≤ ∑ e, P (right e) := Finset.sum_le_sum (fun e _ => supported_gram hP _ _ (hX e) (hR e))
    _ = ∑ j ∈ (Finset.univ : Finset E).image right, P j := by
      rw [Finset.sum_image (fun _ _ _ _ hh => hRight hh)]
    _ ≤ ∑ j, P j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => (hP.pos j).nonneg)
    _ = 1 := hP.sum_eq

theorem rectangle_sum_exact_error {P : J → M} (hP : Partition P) (left : E → J)
    (hLeft : Function.Injective left) (X : E → M) (hL : ∀ e, P (left e) * X e = X e) :
    ‖∑ e, X e‖ ^ 2 = ∑ e, ‖X e‖ ^ 2 :=
  norm_sum_orthogonal X (left_supported_orthogonal hP left hLeft X hL)

end Papers.LowTotalDegree.BCSHalting.ALTMatchedRectangleTest
