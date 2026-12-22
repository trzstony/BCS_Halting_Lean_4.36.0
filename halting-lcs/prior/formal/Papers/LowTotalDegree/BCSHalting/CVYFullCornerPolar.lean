module

public import Papers.LowTotalDegree.BCSHalting.PolarCornerBothSides
import Mathlib.Tactic

/-! Both signs of a generator use one corner polar unitary and have squared
error at most twice its outgoing cross-projection leakage. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullCornerPolar

open Matrix SlofstraSixRows PolarCornerError PolarCornerBothSides CornerWordTransport
open scoped Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

set_option maxHeartbeats 600000 in
-- Expand the four supported products and use cyclicity of trace.
theorem comm_sq_eq_two_leakage (U : unitary M) (P : M)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    ‖(U : M) * P - P * (U : M)‖ ^ 2 = 2 * ‖(1 - P) * (U : M) * P‖ ^ 2 := by
  let u : M := U
  let X := u * P
  let Y := P * u
  let Z := P * u * P
  let W := uᴴ * P * u * P
  have hXZ : P * X = Z := (Matrix.mul_assoc P u P).symm
  have hPZ : P * Z = Z := by
    dsimp only [Z]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
  have hZP : Zᴴ * P = Zᴴ := by
    simpa only [Matrix.conjTranspose_mul, hP.eq] using
      congrArg Matrix.conjTranspose hPZ
  have hZX : Zᴴ * X = Zᴴ * Z := calc
    _ = (Zᴴ * P) * X := by rw [hZP]
    _ = Zᴴ * (P * X) := Matrix.mul_assoc _ _ _
    _ = _ := congrArg (fun T : M => Zᴴ * T) hXZ
  have hW : W * P = W := by
    dsimp only [W]
    rw [Matrix.mul_assoc _ P P, hPP]
  have hYX : Yᴴ * X = W := by
    simp only [X, Y, W, Matrix.conjTranspose_mul, hP.eq, Matrix.mul_assoc]
  have hZZ : Zᴴ * Z = P * W := by
    simp only [Z, W, Matrix.conjTranspose_mul, hP.eq]
    calc
      _ = P * uᴴ * (P * P) * u * P := by noncomm_ring
      _ = _ := by rw [hPP]; noncomm_ring
  have htr : (Yᴴ * X).trace = (Zᴴ * Z).trace := by
    rw [hYX, hZZ, Matrix.trace_mul_comm P W, hW]
  have hX : ‖X‖ = ‖P‖ := frobenius_unitary_mul U P
  have hY : ‖Y‖ = ‖P‖ := frobenius_mul_unitary U P
  have hLeak : (1 - P) * u * P = X - Z := by
    simp only [X, Z, Matrix.sub_mul, Matrix.one_mul]
  change ‖X - Y‖ ^ 2 = 2 * ‖(1 - P) * u * P‖ ^ 2
  rw [hLeak, square_difference, square_difference, htr, hZX, ← norm_sq_gram, hX, hY]
  ring

theorem exists_polar_leakage (U : unitary M) (P : M)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    ∃ B : CornerUnitary P,
      ‖(U : M) * P - B.val‖ ^ 2 ≤ 2 * ‖(1 - P) * (U : M) * P‖ ^ 2 ∧
      ‖(U : M)ᴴ * P - B.valᴴ‖ ^ 2 ≤ 2 * ‖(1 - P) * (U : M) * P‖ ^ 2 := by
  obtain ⟨B, hR, hL⟩ := exists_both_errors U P hP hPP
  rw [comm_sq_eq_two_leakage U P hP hPP] at hR hL
  refine ⟨B, hR, ?_⟩
  have he : (P * (U : M) - B.val)ᴴ = (U : M)ᴴ * P - B.valᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hP.eq]
  rw [← he, Matrix.frobenius_norm_conjTranspose]
  exact hL

def cornerAdj {P : M} (hP : P.IsHermitian) (V : CornerUnitary P) : CornerUnitary P where
  val := V.valᴴ
  left := by
    simpa only [Matrix.conjTranspose_mul, hP.eq] using congrArg Matrix.conjTranspose V.right
  right := by
    simpa only [Matrix.conjTranspose_mul, hP.eq] using congrArg Matrix.conjTranspose V.left
  gram := by rw [Matrix.conjTranspose_conjTranspose, V.cogram]
  cogram := by rw [Matrix.conjTranspose_conjTranspose, V.gram]

end Papers.LowTotalDegree.BCSHalting.CVYFullCornerPolar
