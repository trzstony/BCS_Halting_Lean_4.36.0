module

public import Papers.LowTotalDegree.GridSlotSupport
public import Papers.LowTotalDegree.BCSHalting.VectorDeviation
public import Papers.LowTotalDegree.Round
import Mathlib.Tactic

/-! Dilation-slot errors bound actual probability deviations of normalized
weighted ensemble columns, without averaging the slot POVM first. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators MatrixOrder ComplexOrder

variable {T I A N H : Type} [Fintype T] [Fintype I] [Fintype A] [Fintype N] [Fintype H]

omit [Fintype T] [Fintype I] [Fintype A] in
/-- Applying the adjoint of a rectangular isometry cannot increase the
Hilbert--Schmidt norm. -/
theorem grid_rectAdjoint_contract [DecidableEq N]
    (V : Matrix H N ℂ) (hV : Vᴴ * V = 1) (U : Matrix H N ℂ) :
    rectSquare (Vᴴ * U) ≤ rectSquare U := by
  classical
  have h : (1 - V * Vᴴ).PosSemidef :=
    (Round.isProj_of_isometry hV).one_sub.posSemidef
  have ht := (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same U).trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
    sub_nonneg] at ht
  simpa only [rectSquare, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc] using ht

/-- The weighted, squared maximal discrepancy of each tested slot is at
most the measured one-point lift cost squared. This works for the actual
ordered slot or for the hidden uniform slot in the same statement. -/
theorem grid_slot_probability_deviation [DecidableEq N] [Nonempty A]
    (V : T → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (E : T → A → Matrix H H ℂ) (M : T → A → Matrix N N ℂ)
    (u : I → N → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, vectorSquare (u i) = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hdom : (X * X - ∑ i, (w i : ℂ) • vecMulVec (u i) (star (u i))).PosSemidef) :
    ∃ dev : T → I → ℝ,
      (∀ t i, 0 ≤ dev t i) ∧
      (∀ t i a,
        |realForm ((V t)ᴴ * E t a * V t) (u i) (u i) - realForm (M t a) (u i) (u i)| ≤ dev t i) ∧
      (𝔼 t, ∑ i, w i * (dev t i) ^ 2) ≤
        𝔼 t, ∑ a, rectSquare (localDilationError (V t) (E t a) (M t a) * X) := by
  classical
  let B t a := (V t)ᴴ * E t a * V t
  have hex (t : T) (i : I) :=
    exists_realForm_max_deviation (B t) (M t) (u i)
  choose a ha using hex
  let dev t i := |realForm (B t (a t i) - M t (a t i)) (u i) (u i)|
  refine ⟨dev, fun _ _ => abs_nonneg _, ha, ?_⟩
  refine expect_le_expect fun t _ => ?_
  have h := weighted_vector_deviation u w hw hu (fun a => B t a - M t a) X
    (by simpa only [hX.eq] using hdom) (dev t) (a t)
    (fun i => by rw [show dev t i = _ from rfl, sq_abs])
  refine h.trans (sum_le_sum fun a _ => ?_)
  have he : (B t a - M t a) * X =
      (V t)ᴴ * (localDilationError (V t) (E t a) (M t a) * X) := by
    simp only [B, Matrix.mul_sub, Matrix.sub_mul, localDilationError, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V t)ᴴ (V t), hV t, Matrix.one_mul]
  rw [he]
  exact grid_rectAdjoint_contract _ (hV t) _

end Papers.LowTotalDegree.Grid
