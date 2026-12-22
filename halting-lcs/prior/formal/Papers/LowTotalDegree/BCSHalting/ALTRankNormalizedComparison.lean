module

public import Papers.LowTotalDegree.BCSHalting.ALTLocalToAmbientComparison
public import Papers.LowTotalDegree.BCSHalting.TracialMatrixQuotient
import Mathlib.Tactic

/-! Normalize the final compression loss by the original dimension.
Only the retained uniform error and normalized trace losses survive. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTRankNormalizedComparison

open Matrix Round ALTProjectionThreshold TracialMatrixQuotient
open scoped Matrix.Norms.Frobenius ComplexOrder

theorem trace_bounds {d : Type} [Fintype d]
    (P : Matrix d d ℂ) (hP : IsProj P) :
    0 ≤ P.trace.re ∧ P.trace.re ≤ Fintype.card d := by
  classical
  have hQ : IsProj (1 - P) := complement_projection _ hP.1 hP.2
  have h₀ := (Complex.nonneg_iff.mp hP.posSemidef.trace_nonneg).1
  have h₁ := (Complex.nonneg_iff.mp hQ.posSemidef.trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re, Matrix.trace_one, Complex.natCast_re] at h₁
  exact ⟨h₀, sub_nonneg.mp h₁⟩

theorem normalized {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (P Q Z : Matrix d d ℂ) (hP : IsProj P) (hQ : IsProj Q)
    (ℓ η ε : ℝ) (_hl : 0 ≤ ℓ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hLoss : (1 - P).trace.re / Fintype.card d ≤ ℓ)
    (hTrim : (P - Q).trace.re ≤ η * P.trace.re)
    (hZ : ‖Z‖ ≤ Real.sqrt (2 * (1 - P).trace.re) + ε * Real.sqrt P.trace.re +
      Real.sqrt (1 - Q).trace.re) :
    ‖Z‖ / Real.sqrt (Fintype.card d) ≤ Real.sqrt (2 * ℓ) + ε + Real.sqrt (ℓ + η) := by
  let m : ℝ := Fintype.card d
  have hm : 0 < m := by dsimp [m]; positivity
  have hS : 0 < √m := Real.sqrt_pos.mpr hm
  have hp := trace_bounds P hP
  have hPc : IsProj (1 - P) := complement_projection P hP.1 hP.2
  have hP0 : 0 ≤ (1 - P).trace.re := (Complex.nonneg_iff.mp hPc.posSemidef.trace_nonneg).1
  have hQc : IsProj (1 - Q) := complement_projection Q hQ.1 hQ.2
  have hQ0 : 0 ≤ (1 - Q).trace.re := (Complex.nonneg_iff.mp hQc.posSemidef.trace_nonneg).1
  have hTrim' : (P - Q).trace.re / m ≤ η := by
    apply (div_le_iff₀ hm).2
    exact hTrim.trans (mul_le_mul_of_nonneg_left hp.2 hη)
  have hsum : (1 - Q).trace.re = (1 - P).trace.re + (P - Q).trace.re := by
    rw [← Complex.add_re, ← Matrix.trace_add]
    congr 2
    abel
  have hQbound : (1 - Q).trace.re / m ≤ ℓ + η := by
    rw [hsum, add_div]
    exact add_le_add hLoss hTrim'
  have hFirst : √(2 * (1 - P).trace.re) / √m ≤ √(2 * ℓ) := by
    rw [← Real.sqrt_div (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hP0)]
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hLoss (by norm_num)
  have hMiddle : ε * √P.trace.re / √m ≤ ε := by
    rw [mul_div_assoc]
    have hRatio : √P.trace.re / √m ≤ 1 :=
      (div_le_one hS).2 (Real.sqrt_le_sqrt hp.2)
    exact (mul_le_mul_of_nonneg_left hRatio hε).trans_eq (mul_one ε)
  have hLast : √(1 - Q).trace.re / √m ≤ √(ℓ + η) := by
    rw [← Real.sqrt_div hQ0]
    exact Real.sqrt_le_sqrt hQbound
  exact (div_le_div_of_nonneg_right hZ hS.le).trans (by
    rw [add_div, add_div]
    exact add_le_add (add_le_add hFirst hMiddle) hLast)

end Papers.LowTotalDegree.BCSHalting.ALTRankNormalizedComparison
