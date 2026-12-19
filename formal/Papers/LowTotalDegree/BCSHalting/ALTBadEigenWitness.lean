module

public import Papers.LowTotalDegree.BCSHalting.ALTReconstructClipping
public import Papers.LowTotalDegree.BCSHalting.ALTBadRectangleDefect
import Mathlib.Tactic

/-! The actual clipped, supported contraction detecting one bad
rectangular eigenvalue, with exact ALT lower bound Mρ⁶/32. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTBadEigenWitness

open Matrix Round ALTActualSymmetricPower ALTReconstructClipping ALTBadRectangleDefect
open ALTSignedMatrixFamily
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

theorem bad_eigen_witness (F : M →ₗ[ℂ] M) (v p q : M) (hp : IsProj p) (hq : IsProj q)
    (hL : p * v = v) (hR : v * q = v) (lam σ ρ : ℝ) (hv : v ≠ 0)
    (hρ : 0 < ρ) (hLam : ρ ≤ |lam|) (hOne : ρ ≤ 1 - lam)
    (hHalf : lam ^ 2 / 2 ≤ lam ^ 2 - σ)
    (hMoment : (lam ^ 2 - σ) * ‖vᴴ * v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (hSym : ∀ A C, traceInner A (F C) = traceInner (F A) C) (hEig : F v = lam • v) :
    ∃ B : M, Contraction B ∧ p * B = B ∧ B * q = B ∧
      ‖v‖ ^ 2 * ρ ^ 6 / 32 ≤ ‖F (F B) - F B‖ ^ 2 := by
  let D : ℝ := lam ^ 2 - σ
  have hD : 0 < D := by
    have h1 : 0 < lam ^ 2 := by
      rw [← sq_abs]
      exact sq_pos_of_pos (hρ.trans_le hLam)
    exact (half_pos h1).trans_le hHalf
  let R : ℝ := 2 / √D
  have hRpos : 0 < R := div_pos (by norm_num) (Real.sqrt_pos.mpr hD)
  have hR2 : R ^ 2 = 4 / D := by
    dsimp [R]
    rw [div_pow, Real.sq_sqrt hD.le]
    norm_num
  obtain ⟨B, hB, hBL, hBR, hClip⟩ := exists_rectangle_clip v p q hp hq hL hR R hRpos
  refine ⟨B, hB, hBL, hBR, ?_⟩
  have hClip' : ‖v - R • B‖ ^ 2 ≤ ‖v‖ ^ 2 / 4 := by
    apply hClip.trans
    rw [hR2, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by rw [mul_comm]; exact hMoment) (by norm_num)
  have hMain := defect_from_eigen_clip F v B lam R (by linarith) hRpos hv hSym hEig hClip'
  apply le_trans _ hMain
  have hDenom : 4 * R ^ 2 = 16 / D := by
    rw [hR2, ← mul_div_assoc]
    norm_num
  rw [hDenom, div_div_eq_mul_div]
  have hLam2 : ρ ^ 2 ≤ lam ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hρ.le hLam 2
  have hOne2 : ρ ^ 2 ≤ (1 - lam) ^ 2 := pow_le_pow_left₀ hρ.le hOne 2
  have hLam4 : ρ ^ 4 ≤ lam ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg ρ) hLam2 2
  calc
    _ = ‖v‖ ^ 2 * (ρ ^ 4 * ρ ^ 2) / 32 := by ring
    _ ≤ ‖v‖ ^ 2 * (lam ^ 4 * (1 - lam) ^ 2) / 32 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul hLam4 hOne2 (sq_nonneg ρ) (by positivity)) (sq_nonneg _)) (by norm_num)
    _ = (‖v‖ ^ 2 * lam ^ 2 * (1 - lam) ^ 2) * (lam ^ 2 / 2) / 16 := by ring
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHalf (by positivity))
        (by norm_num)

end Papers.LowTotalDegree.BCSHalting.ALTBadEigenWitness
