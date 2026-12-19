module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventDifference
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! The concrete positive contraction increments in ALT Lemma 3.3.
They telescope to a contraction and each increment has the rank bound
of the corresponding projection. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTPositiveResolventSteps

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

def shift (lam : ℝ) (S : Mat) : Mat := lam • 1 + S

def resolvent (lam : ℝ) (S : Mat) : Mat := Ring.inverse (shift lam S)

omit [Fintype n] in
theorem shift_posDef (lam : ℝ) (hL : 0 < lam) (S : Mat) (hS : S.PosSemidef) :
    (shift lam S).PosDef := (Matrix.PosDef.one.smul hL).add_posSemidef hS

theorem resolvent_mul (lam : ℝ) (hL : 0 < lam) (S : Mat) (hS : S.PosSemidef) :
    resolvent lam S * shift lam S = 1 :=
  Ring.inverse_mul_cancel _ (shift_posDef lam hL S hS).isUnit

theorem mul_resolvent (lam : ℝ) (hL : 0 < lam) (S : Mat) (hS : S.PosSemidef) :
    shift lam S * resolvent lam S = 1 :=
  Ring.mul_inverse_cancel _ (shift_posDef lam hL S hS).isUnit

theorem resolvent_nonneg (lam : ℝ) (hL : 0 < lam) (S : Mat) (hS : S.PosSemidef) :
    0 ≤ resolvent lam S := by
  let h := shift_posDef lam hL S hS
  obtain ⟨u, hu⟩ := h.isUnit
  unfold resolvent
  rw [← hu, Ring.inverse_unit]
  exact CFC.inv_nonneg_of_nonneg u (hu.symm ▸ h.posSemidef.nonneg)

theorem resolvent_antitone (lam : ℝ) (hL : 0 < lam) (S T : Mat) (hS : S.PosSemidef)
    (hT : T.PosSemidef) (hST : S ≤ T) : resolvent lam T ≤ resolvent lam S := by
  have hST' : shift lam S ≤ shift lam T :=
    add_le_add (le_refl (lam • (1 : Mat))) hST
  let h := shift_posDef lam hL S hS
  obtain ⟨u, hu⟩ := h.isUnit
  obtain ⟨v, hv⟩ := (shift_posDef lam hL T hT).isUnit
  have hP : 0 ≤ (u : Mat) := by rw [hu]; exact h.posSemidef.nonneg
  have hst : (u : Mat) ≤ (v : Mat) := by rw [hu, hv]; exact hST'
  unfold resolvent
  rw [← hu, ← hv, Ring.inverse_unit, Ring.inverse_unit]
  exact CStarAlgebra.inv_le_inv hP hst

theorem resolvent_zero (lam : ℝ) (hL : 0 < lam) : resolvent lam (0 : Mat) = lam⁻¹ • 1 := by
  have hMul := resolvent_mul lam hL (0 : Mat) Matrix.PosSemidef.zero
  simp only [shift, add_zero] at hMul
  calc
    _ = resolvent lam 0 * ((lam • (1 : Mat)) * (lam⁻¹ • (1 : Mat))) := by
      rw [smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel₀ hL.ne',
        one_smul, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hMul, Matrix.one_mul]

def increment (lam : ℝ) (S F : Mat) : Mat := lam • (resolvent lam S - resolvent lam (S + F))

theorem increment_bounds (lam : ℝ) (hL : 0 < lam) (S F : Mat) (hS : S.PosSemidef)
    (hF : F.PosSemidef) : 0 ≤ increment lam S F ∧ increment lam S F ≤ 1 := by
  have hST : S ≤ S + F := le_add_of_nonneg_right hF.nonneg
  have hR := resolvent_antitone lam hL S (S + F) hS (hS.add hF) hST
  have hR0 := resolvent_antitone lam hL 0 S Matrix.PosSemidef.zero hS hS.nonneg
  unfold increment
  refine ⟨smul_nonneg hL.le (sub_nonneg.mpr hR), ?_⟩
  calc
    _ ≤ lam • resolvent lam S :=
      smul_le_smul_of_nonneg_left (sub_le_self _ (resolvent_nonneg lam hL _ (hS.add hF))) hL.le
    _ ≤ lam • resolvent lam 0 := smul_le_smul_of_nonneg_left hR0 hL.le
    _ = 1 := by rw [resolvent_zero lam hL, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

theorem increment_woodbury (lam : ℝ) (hL : 0 < lam) (S F : Mat) (hS : S.PosSemidef)
    (hF : F.PosSemidef) (hF₂ : F * F = F) :
    increment lam S F =
      lam • (resolvent lam S * F * Ring.inverse (1 + F * resolvent lam S * F) *
        F * resolvent lam S) := by
  let R := resolvent lam S
  let T := resolvent lam (S + F)
  let B := 1 + F * R * F
  have hP : (F * R * F).PosSemidef := by
    have hr := Matrix.nonneg_iff_posSemidef.mp (resolvent_nonneg lam hL S hS)
    simpa only [hF.isHermitian.eq] using hr.conjTranspose_mul_mul_same F
  have hB : B.PosDef := Matrix.PosDef.one.add_posSemidef hP
  have he : T * (shift lam S + F) = 1 := by
    simpa only [shift, add_assoc] using resolvent_mul lam hL (S + F) (hS.add hF)
  unfold increment
  exact congrArg (lam • ·) (ALTResolventDifference.woodbury_idempotent
    (shift lam S) R T F (Ring.inverse B) (mul_resolvent lam hL S hS) he hF₂
    (Ring.mul_inverse_cancel B hB.isUnit))

theorem increment_rank_le (lam : ℝ) (hL : 0 < lam) (S F : Mat) (hS : S.PosSemidef)
    (hF : F.PosSemidef) (hF₂ : F * F = F) : (increment lam S F).rank ≤ F.rank := by
  let R := resolvent lam S
  let C := Ring.inverse (1 + F * R * F)
  let W := R * F * C * F * R
  have he : increment lam S F = lam • W := increment_woodbury lam hL S F hS hF hF₂
  have hc : lam • W = (↑lam : ℂ) • W := RCLike.real_smul_eq_coe_smul (K := ℂ) lam W
  have hr : ((↑lam : ℂ) • W).rank = W.rank :=
    rank_smul_of_mem_nonZeroDivisors W
      (mem_nonZeroDivisors_of_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne'))
  rw [he, hc, hr]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))

end Papers.LowTotalDegree.BCSHalting.ALTPositiveResolventSteps
