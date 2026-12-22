module

public import Papers.LowTotalDegree.BCSHalting.ALTUnitarySplit
public import Papers.LowTotalDegree.BCSHalting.CornerWordTransport
public import Papers.LowTotalDegree.Round
import Mathlib.Tactic

/-! Two-unitary split on a literal matrix corner. Extend the contraction
by the identity on the complement; strict convexity forces both standard
unitary completions to fix that complement. No change of dimension. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCornerUnitarySplit

open Matrix Round SlofstraSixRows CornerWordTransport ALTTraceCoverage
open ALTUnitarySplit PolarCornerError
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

theorem fixes_right_of_average (A B : unitary M) (D T : M)
    (hAvg : (1 / 2 : ℝ) • ((A : M) + (B : M)) = D) (hDT : D * T = T) :
    (A : M) * T = T ∧ (B : M) * T = T := by
  let X : M := (A : M) * T
  let Y : M := (B : M) * T
  have hX : ‖X‖ = ‖T‖ := frobenius_unitary_mul A T
  have hY : ‖Y‖ = ‖T‖ := frobenius_unitary_mul B T
  have h₀ : (1 / 2 : ℝ) • (X + Y) = T := by
    unfold X Y
    rw [← Matrix.add_mul, ← smul_mul_assoc, hAvg, hDT]
  have hSum : X + Y = (2 : ℝ) • T := by
    rw [← h₀, smul_smul]
    norm_num
  have h1 := square_difference X Y
  have h2 := square_difference X (-Y)
  rw [sub_neg_eq_add, norm_neg, Matrix.conjTranspose_neg, Matrix.neg_mul,
    Matrix.trace_neg, Complex.neg_re, hSum, norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), hX, hY] at h2
  rw [hX, hY] at h1
  have hD : ‖X - Y‖ ^ 2 = 0 := by nlinarith only [h1, h2]
  have hXY : X = Y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hD))
  have hXT : X = T := by
    apply sub_eq_zero.mp
    have hh : (2 : ℝ) • (X - T) = 0 := by
      rw [smul_sub, ← hSum, ← hXY, two_smul, sub_self]
    exact (smul_eq_zero.mp hh).resolve_left two_ne_zero
  exact ⟨hXT, hXY.symm.trans hXT⟩

theorem corner_of_fixed (U : unitary M) (e : M) (he : IsProj e)
    (hU : (U : M) * (1 - e) = 1 - e) :
    ∃ C : CornerUnitary e, C.val = (U : M) - (1 - e) := by
  let u : M := U
  let T := 1 - e
  have hT : IsProj T := he.one_sub
  have hUT : u * T = T := hU
  have huu : uᴴ * u = 1 := Unitary.coe_star_mul_self U
  have huu' : u * uᴴ = 1 := Unitary.coe_mul_star_self U
  have hTU : T * u = T := by
    have h : uᴴ * T = T := by rw [← hUT, ← Matrix.mul_assoc, huu, Matrix.one_mul, hUT]
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hT.1] using
      congrArg Matrix.conjTranspose h
  have hue : u * e = u - T := by
    rw [show e = 1 - T by unfold T; abel, Matrix.mul_sub, Matrix.mul_one, hUT]
  have heu : e * u = u - T := by
    rw [show e = 1 - T by unfold T; abel, Matrix.sub_mul, Matrix.one_mul, hTU]
  have hComm : e * u = u * e := heu.trans hue.symm
  let C := u * e
  have hL : e * C = C := by unfold C; rw [← Matrix.mul_assoc, hComm, Matrix.mul_assoc, he.2]
  have hR : C * e = C := by unfold C; rw [Matrix.mul_assoc, he.2]
  have hG : Cᴴ * C = e := by
    unfold C
    rw [Matrix.conjTranspose_mul, he.1, ← Matrix.mul_assoc, Matrix.mul_assoc e uᴴ u,
      huu, Matrix.mul_one, he.2]
  have hCo : C * Cᴴ = e := by
    unfold C
    rw [Matrix.conjTranspose_mul, he.1, ← Matrix.mul_assoc, Matrix.mul_assoc u e e,
      he.2, ← hComm, Matrix.mul_assoc, huu', Matrix.mul_one]
  exact ⟨⟨C, hL, hR, hG, hCo⟩, hue⟩

theorem exists_corner_split (U : unitary M) (e : M) (he : IsProj e) :
    let b := e * (U : M) * e
    ∃ Cpos Cneg : CornerUnitary e,
      (1 / 2 : ℝ) • (Cpos.val + Cneg.val) = b ∧
      ‖Cpos.val - b‖ ^ 2 = traceR (e - bᴴ * b) ∧
      ‖Cneg.val - b‖ ^ 2 = traceR (e - bᴴ * b) := by
  let b := e * (U : M) * e
  let T := 1 - e
  let D := b + T
  let u : M := U
  have hT : IsProj T := he.one_sub
  have heT : e * T = 0 := by unfold T; rw [Matrix.mul_sub, Matrix.mul_one, he.2, sub_self]
  have hTe : T * e = 0 := by unfold T; rw [Matrix.sub_mul, Matrix.one_mul, he.2, sub_self]
  have hbT : b * T = 0 := by unfold b; rw [Matrix.mul_assoc, heT, Matrix.mul_zero]
  have hTb : T * b = 0 := by
    unfold b
    rw [← Matrix.mul_assoc T (e * u), ← Matrix.mul_assoc T e, hTe, Matrix.zero_mul,
      Matrix.zero_mul]
  have hbt : bᴴ * T = 0 := by
    simpa only [Matrix.conjTranspose_mul, hT.1, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hTb
  have htb : T * bᴴ = 0 := by
    simpa only [Matrix.conjTranspose_mul, hT.1, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hbT
  have hGram : Dᴴ * D = bᴴ * b + T := by
    unfold D
    simp only [Matrix.conjTranspose_add, hT.1, Matrix.add_mul, Matrix.mul_add, hbt, hTb, hT.2,
      add_zero, zero_add]
  have hPSD : (e - bᴴ * b).PosSemidef := by
    have h := hT.posSemidef.conjTranspose_mul_mul_same (u * e)
    have hu : uᴴ * u = 1 := Unitary.coe_star_mul_self U
    have hee : (u * e)ᴴ * (u * e) = e := by
      rw [Matrix.conjTranspose_mul, he.1, ← Matrix.mul_assoc, Matrix.mul_assoc e uᴴ u, hu,
        Matrix.mul_one, he.2]
    have hb : (u * e)ᴴ * e * (u * e) = bᴴ * b := by
      unfold b
      simp only [Matrix.conjTranspose_mul, he.1]
      calc
        _ = (e * uᴴ) * e * u * e := by noncomm_ring
        _ = (e * uᴴ) * (e * e) * u * e := by rw [he.2]
        _ = _ := by noncomm_ring
    unfold T at h
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hee, hb] at h
    exact h
  have hDps : Dᴴ * D ≤ 1 := by
    apply Matrix.le_iff.mpr
    rw [hGram, show (1 : M) - (bᴴ * b + T) = e - bᴴ * b by unfold T; abel]
    exact hPSD
  have hDT : D * T = T := by unfold D; rw [Matrix.add_mul, hbT, hT.2, zero_add]
  obtain ⟨Upos, Uneg, hMean, hUp, hDown⟩ := exists_unitary_split D hDps
  obtain ⟨hPlus, hMinus⟩ := fixes_right_of_average Upos Uneg D T hMean hDT
  obtain ⟨Cpos, hCpos⟩ := corner_of_fixed Upos e he hPlus
  obtain ⟨Cneg, hCneg⟩ := corner_of_fixed Uneg e he hMinus
  change Cpos.val = (Upos : M) - T at hCpos
  change Cneg.val = (Uneg : M) - T at hCneg
  have hTrace : traceR (1 - Dᴴ * D) = traceR (e - bᴴ * b) := by
    rw [hGram, show (1 : M) - (bᴴ * b + T) = e - bᴴ * b by unfold T; abel]
  refine ⟨Cpos, Cneg, ?_, ?_, ?_⟩
  · change (1 / 2 : ℝ) • (Cpos.val + Cneg.val) = b
    rw [hCpos, hCneg, show (Upos : M) - T + ((Uneg : M) - T) =
      ((Upos : M) + (Uneg : M)) - (2 : ℝ) • T by rw [two_smul]; abel,
      smul_sub, hMean, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    unfold D
    abel
  · change ‖Cpos.val - b‖ ^ 2 = _
    rw [hCpos, show (Upos : M) - T - b = (Upos : M) - D by unfold D; abel, hUp, hTrace]
  · change ‖Cneg.val - b‖ ^ 2 = _
    rw [hCneg, show (Uneg : M) - T - b = (Uneg : M) - D by unfold D; abel, hDown, hTrace]

end Papers.LowTotalDegree.BCSHalting.ALTCornerUnitarySplit
