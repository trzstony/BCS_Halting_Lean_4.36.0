module

public import Papers.LowTotalDegree.BCSHalting.ALTPartitionStretch
public import Papers.LowTotalDegree.Round
public import PaperLib.Analysis.Matrix.UnitaryPolar
import Mathlib.Tactic

/-! Partial polar factors with a fixed source projection, including singular
sources. A square lower bound on that source yields an actual modulus lower
bound without needing an operator-monotone-square-root theorem. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTSupportedPolar

open Matrix Round ALTStretchProjection
open scoped MatrixOrder ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

theorem inverse_nonneg (D : Mat) (hD : D.PosDef) : 0 ≤ Ring.inverse D := by
  obtain ⟨u, hu⟩ := hD.isUnit
  rw [← hu, Ring.inverse_unit]
  exact CFC.inv_nonneg_of_nonneg u (hu.symm ▸ hD.posSemidef.nonneg)

theorem commute_ring_inverse (D B : Mat) (hD : IsUnit D) (h : Commute D B) :
    Commute (Ring.inverse D) B := by
  change Ring.inverse D * B = B * Ring.inverse D
  apply (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hD).mpr
  rw [← Matrix.mul_assoc, h.eq, Matrix.mul_assoc, Ring.mul_inverse_cancel _ hD,
    Matrix.mul_one]

omit [DecidableEq n] in
theorem modulus_lower (C P : Mat) (hC : C.PosSemidef) (hP : IsProj P)
    (hCP : C * P = C) (b : ℝ) (hb : 0 < b) (hLower : b ^ 2 • P ≤ C * C) :
    b • P ≤ C := by
  classical
  let T := 1 - P
  let D := C + b • P + T
  let L := C - b • P
  let B := C * C - b ^ 2 • P
  have hPC : P * C = C := by
    have h := congrArg Matrix.conjTranspose hCP
    simpa only [Matrix.conjTranspose_mul, hP.1, hC.isHermitian.eq] using h
  let c := min b 1
  have hc : 0 < c := lt_min hb zero_lt_one
  have he : D = c • (1 : Mat) + (C + (b - c) • P + (1 - c) • T) := by
    unfold D T
    module
  have hD : D.PosDef := by
    rw [he]
    exact (Matrix.PosDef.one.smul hc).add_posSemidef
      ((hC.add (hP.posSemidef.smul (sub_nonneg.mpr (min_le_left _ _)))).add
        (hP.one_sub.posSemidef.smul (sub_nonneg.mpr (min_le_right _ _))))
  have hDL : D * L = B := by
    unfold D L B T
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, mul_smul_comm,
      smul_mul_assoc, hCP, hPC, hP.2, pow_two]
    module
  have hLD : L * D = B := by
    unfold D L B T
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_smul_comm,
      smul_mul_assoc, hCP, hPC, hP.2, pow_two]
    module
  have hComm : Commute D B := by
    change D * B = B * D
    calc
      D * B = D * (L * D) := by rw [hLD]
      _ = (D * L) * D := (Matrix.mul_assoc _ _ _).symm
      _ = B * D := by rw [hDL]
  have hMul : Ring.inverse D * B = L :=
    (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hD.isUnit).mpr hDL.symm
  rw [← sub_nonneg]
  change 0 ≤ L
  rw [← hMul]
  exact Commute.mul_nonneg (inverse_nonneg D hD) (sub_nonneg.mpr hLower)
    (commute_ring_inverse D B hD.isUnit hComm)

set_option linter.unusedDecidableInType false in
theorem abs_source (A P : Mat) (hP : IsProj P) (hAP : A * P = A) :
    CFC.abs A * P = CFC.abs A := by
  let C := CFC.abs A
  let T := 1 - P
  have hT : Tᴴ = T := hP.one_sub.1
  have hC : Cᴴ = C := (Matrix.isHermitian_abs A).eq
  have hC₂ : C * C = Aᴴ * A := CFC.abs_mul_abs A
  have hAT : A * T = 0 := by
    change A * (1 - P) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, hAP, sub_self]
  have hZero : (C * T)ᴴ * (C * T) = 0 := by
    rw [Matrix.conjTranspose_mul, hT, hC]
    calc
      _ = T * (C * C) * T := by noncomm_ring
      _ = T * Aᴴ * (A * T) := by rw [hC₂]; noncomm_ring
      _ = 0 := by rw [hAT, Matrix.mul_zero]
  have hCT := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by rw [hZero, Matrix.trace_zero])
  change C * (1 - P) = 0 at hCT
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hCT
  exact hCT.symm

theorem exists_supported_polar (A P : Mat) (hP : IsProj P) (hAP : A * P = A)
    (hGram : IsUnit (ALTStretchProjection.gram P A))
    (b : ℝ) (hb : 0 < b) (hLower : b ^ 2 • P ≤ Aᴴ * A) :
    ∃ J C : Mat, Jᴴ * J = P ∧ J * P = J ∧ C.PosSemidef ∧ P * C = C ∧
      J * C = A ∧ b • P ≤ C ∧ J * Jᴴ = rangeProjection P A := by
  obtain ⟨U, hUC, _, _, _⟩ := Matrix.exists_unitary_polar_package A
  let J : Mat := (U : Mat) * P
  let C : Mat := CFC.abs A
  have hC : C.PosSemidef := Matrix.posSemidef_abs A
  have hC₂ : C * C = Aᴴ * A := CFC.abs_mul_abs A
  have hCP : C * P = C := abs_source A P hP hAP
  have hPC : P * C = C := by
    have h := congrArg Matrix.conjTranspose hCP
    simpa only [Matrix.conjTranspose_mul, hC.isHermitian.eq, hP.1] using h
  have hU : (U : Mat)ᴴ * U = 1 := Unitary.coe_star_mul_self U
  have hJ : Jᴴ * J = P := by
    unfold J
    rw [Matrix.conjTranspose_mul, hP.1, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Mat)ᴴ,
      hU, Matrix.one_mul, hP.2]
  have hJP : J * P = J := by unfold J; rw [Matrix.mul_assoc, hP.2]
  have hJC : J * C = A := by unfold J; rw [Matrix.mul_assoc, hPC]; exact hUC
  have hCl := modulus_lower C P hC hP hCP b hb (hC₂.symm ▸ hLower)
  refine ⟨J, C, hJ, hJP, hC, hPC, hJC, hCl, ?_⟩
  let G := ALTStretchProjection.gram P A
  let R := Ring.inverse G
  have hRC : R * C = C * R := by
    apply commute_ring_inverse G C hGram
    change G * C = C * G
    unfold G ALTStretchProjection.gram
    rw [← hC₂]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hPC, hCP, sub_self, add_zero]
  have hRC₂ : R * (C * C) = P := by
    rw [hC₂]
    exact gram_inv_mul_coGram P A hAP hP.2 hGram
  unfold rangeProjection
  change J * Jᴴ = A * R * Aᴴ
  calc
    _ = J * P * Jᴴ := by rw [hJP]
    _ = J * (C * R * C) * Jᴴ := by
      rw [hRC₂.symm, ← hRC]
      simp only [Matrix.mul_assoc]
    _ = (J * C) * R * (J * C)ᴴ := by
      simp only [Matrix.conjTranspose_mul, hC.isHermitian.eq, Matrix.mul_assoc]
    _ = _ := by rw [hJC]

end Papers.LowTotalDegree.BCSHalting.ALTSupportedPolar
