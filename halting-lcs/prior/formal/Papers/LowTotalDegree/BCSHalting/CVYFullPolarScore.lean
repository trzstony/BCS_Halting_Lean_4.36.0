module

public import Papers.LowTotalDegree.BCSHalting.CVYFullHermitianDefects
public import Papers.LowTotalDegree.BCSHalting.ALTCornerGapFrame
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-! Exact score conversion for the CVY retained P summand. The only
subsequent input is the same-dimension bounded-length stability estimate
applied to the rounded corner unitaries. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullPolarScore

open Matrix Finset Round SlofstraSixRows PolarCornerError ALTCornerGapFrame
open CVYFullHermitianDefects CornerWordTransport
open scoped Matrix.Norms.Frobenius

variable {n F : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

theorem compression_score_gap (U : unitary M) (P Y : M) (hP : IsProj P)
    (hY : Y.IsHermitian) (hYY : Y * Y = P) (hPY : P * Y = Y) :
    ‖(U : M) * P - Y‖ ^ 2 = 2 * (P.trace.re - (hermPart U * Y).trace.re) := by
  let u : M := U
  have hPN : ‖P‖ ^ 2 = P.trace.re := by rw [norm_sq_gram, hP.1, hP.2]
  have hYN : ‖Y‖ ^ 2 = P.trace.re := by rw [norm_sq_gram, hY.eq, hYY]
  have hT : (Yᴴ * (u * P)).trace = (u * Y).trace := by
    rw [hY.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Y * u) P,
      ← Matrix.mul_assoc, hPY, Matrix.trace_mul_comm]
  have hSame : (uᴴ * Y).trace.re = (u * Y).trace.re := by
    have hh : (uᴴ * Y)ᴴ = Y * u := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hY.eq]
    calc
      _ = ((uᴴ * Y)ᴴ).trace.re := by
        rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
      _ = _ := by rw [hh, Matrix.trace_mul_comm]
  have hHalf : (hermPart U * Y).trace.re = (u * Y).trace.re := by
    simp only [hermPart, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      Complex.smul_re, Complex.add_re, smul_eq_mul]
    change (1 / 2 : ℝ) * ((u * Y).trace.re + (uᴴ * Y).trace.re) = _
    rw [hSame]
    ring
  change ‖u * P - Y‖ ^ 2 = _
  rw [square_difference, frobenius_unitary_mul U, hYN, hPN, hT, hHalf]
  ring

theorem score_leakage_gap (U : unitary M) (P Y : M) (hP : IsProj P)
    (hY : Y.IsHermitian) (hYY : Y * Y = P) (hPY : P * Y = Y)
    (B : CornerUnitary P)
    (hB : ‖(U : M) * P - B.val‖ ^ 2 ≤ 2 * ‖(1 - P) * (U : M) * P‖ ^ 2) :
    P.trace.re - (hermPart U * Y).trace.re ≤
      2 * ‖(1 - P) * (U : M) * P‖ ^ 2 + ‖B.val - Y‖ ^ 2 := by
  let X : M := (U : M) * P
  have he : X - Y = (X - B.val) + (B.val - Y) := (sub_add_sub_cancel _ _ _).symm
  have ht : ‖X - Y‖ ≤ ‖X - B.val‖ + ‖B.val - Y‖ :=
    he ▸ norm_add_le (X - B.val) (B.val - Y)
  have hSq : ‖X - Y‖ ^ 2 ≤ 2 * ‖X - B.val‖ ^ 2 + 2 * ‖B.val - Y‖ ^ 2 :=
    ((sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ht).trans
      (by nlinarith only [sq_nonneg (‖X - B.val‖ - ‖B.val - Y‖)])
  change ‖X - B.val‖ ^ 2 ≤ _ at hB
  have score := compression_score_gap U P Y hP hY hYY hPY
  change ‖X - Y‖ ^ 2 = _ at score
  linarith only [hSq, hB, score]

variable [Ring F] [CharP F 2]

theorem representation_reflection (π : Multiplicative F →* unitary M) (g : F) :
    (π (Multiplicative.ofAdd g) : M).IsHermitian ∧
      (π (Multiplicative.ofAdd g) : M) * (π (Multiplicative.ofAdd g) : M) = 1 := by
  let Z := π (Multiplicative.ofAdd g)
  have hg : Multiplicative.ofAdd g * Multiplicative.ofAdd g = 1 :=
    congrArg Multiplicative.ofAdd (CharTwo.add_self_eq_zero g)
  have hZ : Z * Z = 1 := by
    change π (Multiplicative.ofAdd g) * π (Multiplicative.ofAdd g) = 1
    rw [← map_mul, hg, map_one]
  have hZsq : (Z : M) * (Z : M) = 1 := congrArg Subtype.val hZ
  have hU : (Z : M)ᴴ * (Z : M) = 1 := Unitary.star_mul_self_of_mem Z.property
  refine ⟨?_, hZsq⟩
  change (Z : M)ᴴ = (Z : M)
  calc
    _ = (Z : M)ᴴ * ((Z : M) * (Z : M)) := by rw [hZsq, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]

end Papers.LowTotalDegree.BCSHalting.CVYFullPolarScore
