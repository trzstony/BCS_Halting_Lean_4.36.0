module

public import Papers.LowTotalDegree.RevisedTensor.DilationError
import Mathlib.Tactic

/-! Collapse complete outcome sums in the two-sided replacement. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N H J A B : Type*} [Fintype N] [Fintype H] [Fintype J]
  [Fintype A] [Fintype B]

/-- The rectangular squared norm can also be traced on the output space. -/
theorem rectSquare_trace_output (Y : Matrix H N ℂ) :
    rectSquare Y = (Y * Yᴴ).trace.re := by
  rw [rectSquare, trace_mul_comm]

/-- Summing right appendages uses the sum of B†B, not of BB†. -/
theorem right_gram_collapse (Y : Matrix H N ℂ) (b : B → Matrix J N ℂ) :
    (∑ j, rectSquare (Y * (b j)ᴴ)) =
      (Y * (∑ j, (b j)ᴴ * b j) * Yᴴ).trace.re := by
  simp only [rectSquare_trace_output, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Complex.re_sum, ← Matrix.trace_sum,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-- Summing left appendages uses the sum of A†A. -/
theorem left_gram_collapse (Y : Matrix N J ℂ) (a : A → Matrix H N ℂ) :
    (∑ i, rectSquare (a i * Y)) =
      (Yᴴ * (∑ i, (a i)ᴴ * a i) * Y).trace.re := by
  simp only [rectSquare, Matrix.conjTranspose_mul, ← Complex.re_sum, ← Matrix.trace_sum,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

omit [Fintype J] [Fintype B] in
/-- A left marginal cap by X² controls the error with exactly X, not identity. -/
theorem state_gram_collapse (Z : Matrix H N ℂ) (W : A → Matrix N N ℂ)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hW : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef) :
    (∑ i, rectSquare (Z * W i)) ≤ rectSquare (Z * X) := by
  have ht := (Complex.nonneg_iff.mp
    (hW.mul_mul_conjTranspose_same Z).trace_nonneg).1
  simp only [rectSquare_trace_output, Matrix.conjTranspose_mul, hX.eq, Matrix.mul_assoc,
    ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at ht ⊢
  simpa only [Matrix.sum_mul, Matrix.mul_assoc] using sub_nonneg.mp ht

/-- A complete right family disappears, then the square-state marginal controls
all left errors. This is the unrestricted first term of the replacement. -/
theorem complete_right_error [DecidableEq N]
    (Z : Matrix H N ℂ) (W : A → Matrix N N ℂ)
    (b : B → Matrix J N ℂ) (hb : ∑ j, (b j)ᴴ * b j = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hW : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef) :
    (∑ i, ∑ j, rectSquare (Z * W i * (b j)ᴴ)) ≤ rectSquare (Z * X) := by
  have h (i : A) : (∑ j, rectSquare (Z * W i * (b j)ᴴ)) = rectSquare (Z * W i) := by
    rw [right_gram_collapse, hb, Matrix.mul_one, rectSquare_trace_output]
  simp only [h]
  exact state_gram_collapse Z W hX hW

omit [Fintype B] in
theorem rectSquare_adjoint (Y : Matrix H J ℂ) : rectSquare Yᴴ = rectSquare Y := by
  rw [rectSquare, conjTranspose_conjTranspose, ← rectSquare_trace_output]

/-- Reflected version of the complete-family replacement bound. -/
theorem complete_left_error [DecidableEq N]
    (Z : Matrix J N ℂ) (W : A → Matrix N N ℂ)
    (b : B → Matrix H N ℂ) (hb : ∑ j, (b j)ᴴ * b j = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hW : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    (∑ i, ∑ j, rectSquare (b j * W i * Zᴴ)) ≤ rectSquare (Z * X) := by
  have h (i : A) (j : B) : rectSquare (b j * W i * Zᴴ) =
      rectSquare (Z * (W i)ᴴ * (b j)ᴴ) := by
    rw [← rectSquare_adjoint (b j * W i * Zᴴ),
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc]
  simpa only [h, Matrix.conjTranspose_conjTranspose] using
    complete_right_error Z (fun i => (W i)ᴴ) b hb hX
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hW)


variable {L : Type*} [Fintype L]

omit [Fintype N] in
/-- Full Gram completeness is preserved by ordered composition of two outcome families. -/
theorem composed_gram_complete [DecidableEq N] [DecidableEq J]
    (a : A → Matrix L J ℂ) (b : B → Matrix J N ℂ)
    (ha : ∑ i, (a i)ᴴ * a i = 1) (hb : ∑ j, (b j)ᴴ * b j = 1) :
    (∑ ij : A × B, (a ij.1 * b ij.2)ᴴ * (a ij.1 * b ij.2)) = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h (j : B) :
      (∑ i, (a i * b j)ᴴ * (a i * b j)) = (b j)ᴴ * b j := by
    simp only [Matrix.conjTranspose_mul,
      show ∀ i, (b j)ᴴ * (a i)ᴴ * (a i * b j) = (b j)ᴴ * ((a i)ᴴ * a i) * b j
        from fun i => by simp only [Matrix.mul_assoc],
      ← Matrix.sum_mul, ← Matrix.mul_sum, ha]
    rw [Matrix.mul_one]
  simpa only [h] using hb

/-- Restriction to accepted/rejected outcome pairs can only remove squared norm.
Apply this before any complete Gram collapse. -/
theorem restrict_rectSquare_le (Y : A → Matrix H N ℂ) (t : Finset A) :
    (∑ a ∈ t, rectSquare (Y a)) ≤ ∑ a, rectSquare (Y a) := by
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (Y a)).trace_nonneg).1

end Papers.LowTotalDegree.RevisedTensor
