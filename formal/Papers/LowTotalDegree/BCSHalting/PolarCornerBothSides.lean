module
public import Papers.LowTotalDegree.BCSHalting.PolarCornerExistence
public import Papers.LowTotalDegree.BCSHalting.CornerWordTransport
import Mathlib.Tactic

/-! The same polar corner unitary has both the left and right
commutator error bounds required for localized word transport. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PolarCornerBothSides
open Matrix SlofstraSixRows PolarCornerError CornerWordTransport
open scoped Matrix.Norms.Frobenius
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

theorem left_right_polar_errors_eq (U : unitary M) (Q V : M)
    (hQ : Q.IsHermitian) (hQV : Q * V = V) (hVQ : V * Q = V) :
    ‖Q * (U : M) - V‖ ^ 2 = ‖(U : M) * Q - V‖ ^ 2 := by
  have hR : Vᴴ * Q = Vᴴ := by
    simpa only [conjTranspose_mul, hQ.eq] using congrArg Matrix.conjTranspose hQV
  have hL : Q * Vᴴ = Vᴴ := by
    simpa only [conjTranspose_mul, hQ.eq] using congrArg Matrix.conjTranspose hVQ
  have ht : (Vᴴ * (Q * (U : M))).trace = (Vᴴ * ((U : M) * Q)).trace := by
    calc
      _ = (Vᴴ * (U : M)).trace := by rw [← Matrix.mul_assoc, hR]
      _ = (Q * (Vᴴ * (U : M))).trace := by rw [← Matrix.mul_assoc, hL]
      _ = _ := by rw [Matrix.trace_mul_comm Q, Matrix.mul_assoc]
  rw [square_difference, square_difference, frobenius_mul_unitary,
    frobenius_unitary_mul, ht]

theorem exists_both_errors (U : unitary M) (Q : M)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    ∃ V : CornerUnitary Q,
      ‖(U : M) * Q - V.val‖ ^ 2 ≤ ‖(U : M) * Q - Q * (U : M)‖ ^ 2 ∧
      ‖Q * (U : M) - V.val‖ ^ 2 ≤ ‖(U : M) * Q - Q * (U : M)‖ ^ 2 := by
  obtain ⟨V, hl, hr, hgram, hco, hp, hcap⟩ :=
    PolarCornerExistence.exists_polar_corner U Q hQ hQQ
  have hh := polar_error_of_effect U Q V hQ hQQ hgram hco hp hcap
  exact ⟨⟨V, hl, hr, hgram, hco⟩, hh, (left_right_polar_errors_eq U Q V hQ hl hr).trans_le hh⟩

end Papers.LowTotalDegree.BCSHalting.PolarCornerBothSides
