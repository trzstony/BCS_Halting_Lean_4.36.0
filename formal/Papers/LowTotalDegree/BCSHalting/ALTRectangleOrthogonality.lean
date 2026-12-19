module

public import Papers.LowTotalDegree.BCSHalting.ALTMatchedRectangleTest
import Mathlib.Tactic

/-! Different ordered supported rectangles are orthogonal for the trace pairing. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTRectangleOrthogonality

open Matrix

variable {I : Type} [Fintype I]
local notation "M" => Matrix I I ℂ

theorem trace_of_orthogonal_left (X Y P Q : M) (hQ : Qᴴ = Q)
    (hX : P * X = X) (hY : Q * Y = Y) (hQP : Q * P = 0) :
    (Yᴴ * X).trace = 0 := by
  have hY' : Yᴴ * Q = Yᴴ := by
    simpa only [Matrix.conjTranspose_mul, hQ] using congrArg Matrix.conjTranspose hY
  calc
    (Yᴴ * X).trace = ((Yᴴ * Q) * (P * X)).trace := by rw [hY', hX]
    _ = 0 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q P X, hQP,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]

theorem trace_of_orthogonal_right (X Y P Q : M) (hQ : Qᴴ = Q)
    (hX : X * P = X) (hY : Y * Q = Y) (hPQ : P * Q = 0) :
    (Yᴴ * X).trace = 0 := by
  have hY' : Q * Yᴴ = Yᴴ := by
    simpa only [Matrix.conjTranspose_mul, hQ] using congrArg Matrix.conjTranspose hY
  calc
    (Yᴴ * X).trace = ((Q * Yᴴ) * (X * P)).trace := by rw [hY', hX]
    _ = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ X P, Matrix.trace_mul_comm,
        Matrix.mul_assoc (Yᴴ * X) P Q, hPQ, Matrix.mul_zero, Matrix.trace_zero]

theorem trace_of_distinct_rectangles {J : Type} (P : J → M)
    (hH : ∀ i, (P i)ᴴ = P i) (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (X Y : M) (i j k l : J) (hne : (i, j) ≠ (k, l))
    (hXL : P i * X = X) (hXR : X * P j = X)
    (hYL : P k * Y = Y) (hYR : Y * P l = Y) : (Yᴴ * X).trace = 0 := by
  classical
  by_cases hm : k = i
  · obtain rfl := hm
    have hn : j ≠ l := fun hh => hne (by rw [hh])
    exact trace_of_orthogonal_right X Y _ _ (hH l) hXR hYR (hP j l hn)
  · exact trace_of_orthogonal_left X Y _ _ (hH k) hXL hYL (hP k i hm)

theorem trace_of_smul_sum_left {A : Type} [Fintype A] (c : A → ℂ)
    (w : A → M) (X : M) :
    ((∑ a, c a • w a)ᴴ * X).trace = ∑ a, star (c a) * ((w a)ᴴ * X).trace := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

end Papers.LowTotalDegree.BCSHalting.ALTRectangleOrthogonality
