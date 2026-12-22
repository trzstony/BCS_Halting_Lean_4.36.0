module

public import Papers.LowTotalDegree.BCSHalting.ALTProjectionTrace
public import Papers.LowTotalDegree.BCSHalting.ALTTraceCoverage
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import PaperLib.Analysis.Matrix.UnitaryPolar
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic

/-! Exact two-unitary dilation of a contraction on the same space, with
the squared distance used in the scalar-gap correction of ALT §4. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTUnitarySplit

open Matrix SlofstraSixRows ALTTraceCoverage ALTProjectionThreshold
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

theorem hermitian_split (M C : Mat) (hM : Mᴴ = M) (hC : Cᴴ = C)
    (hComm : Commute M C) (hSum : M * M + C * C = 1) :
    (M + Complex.I • C) ∈ unitary Mat ∧ (M - Complex.I • C) ∈ unitary Mat := by
  have hI : star Complex.I = -Complex.I := by simp
  have hCC : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hMix : ((-Complex.I) • C) * (Complex.I • C) = C * C := by
    rw [smul_mul_smul_comm, hCC, one_smul]
  have hMix' : (Complex.I • C) * (Complex.I • C) = -(C * C) := by
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_smul, one_smul]
  constructor <;> apply Matrix.mem_unitaryGroup_iff'.mpr
  · change (M + Complex.I • C)ᴴ * (M + Complex.I • C) = 1
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hM, hC, hI]
    rw [Matrix.add_mul, Matrix.mul_add M, Matrix.mul_add ((-Complex.I) • C), hMix,
      mul_smul_comm, smul_mul_assoc, hComm.eq, neg_smul, ← hSum]
    abel
  · change (M - Complex.I • C)ᴴ * (M - Complex.I • C) = 1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hM, hC, hI, neg_smul,
      sub_neg_eq_add]
    rw [Matrix.mul_sub, Matrix.add_mul M (Complex.I • C) M,
      Matrix.add_mul M (Complex.I • C) (Complex.I • C), hMix', mul_smul_comm,
      smul_mul_assoc, hComm.eq, ← hSum]
    abel

theorem exists_unitary_split (B : Mat) (hB : Bᴴ * B ≤ 1) :
    ∃ U V : unitary Mat, (1 / 2 : ℝ) • ((U : Mat) + (V : Mat)) = B ∧
      ‖(U : Mat) - B‖ ^ 2 = traceR (1 - Bᴴ * B) ∧
      ‖(V : Mat) - B‖ ^ 2 = traceR (1 - Bᴴ * B) := by
  obtain ⟨W, hWB, _, _, _⟩ := Matrix.exists_unitary_polar_package B
  let M := CFC.abs B
  let A := 1 - Bᴴ * B
  let C := CFC.sqrt A
  have hA : 0 ≤ A := sub_nonneg.mpr hB
  have hM : Mᴴ = M := (Matrix.isHermitian_abs B).eq
  have hC : Cᴴ = C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hMM : M * M = Bᴴ * B := CFC.abs_mul_abs B
  have hCC : C * C = A := CFC.sqrt_mul_sqrt_self A hA
  have hComm : Commute M C := by
    change Commute M (CFC.sqrt A)
    rw [CFC.sqrt_eq_real_sqrt A hA]
    have h : Commute M A := by
      unfold A
      rw [← hMM]
      exact (Commute.one_right _).sub_right ((Commute.refl _).mul_right (Commute.refl _))
    exact (h.symm.cfcₙ_real _).symm
  have hOne : M * M + C * C = 1 := by rw [hMM, hCC]; unfold A; abel
  obtain ⟨hP, hN⟩ := hermitian_split M C hM hC hComm hOne
  let P : unitary Mat := ⟨M + Complex.I • C, hP⟩
  let N : unitary Mat := ⟨M - Complex.I • C, hN⟩
  refine ⟨W * P, W * N, ?_, ?_, ?_⟩
  · change (1 / 2 : ℝ) • ((W : Mat) * (M + Complex.I • C) +
        (W : Mat) * (M - Complex.I • C)) = B
    rw [← Matrix.mul_add]
    have h : (M + Complex.I • C) + (M - Complex.I • C) = (2 : ℝ) • M := by
      rw [two_smul]
      abel
    rw [h, mul_smul_comm, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    exact hWB
  · change ‖(W : Mat) * (M + Complex.I • C) - B‖ ^ 2 = _
    have hD : (W : Mat) * (M + Complex.I • C) - B = (W : Mat) * (Complex.I • C) := by
      rw [show B = (W : Mat) * M from hWB.symm, ← Matrix.mul_sub, add_sub_cancel_left]
    rw [hD, frobenius_unitary_mul, norm_smul, Complex.norm_I, one_mul, frobenius_sq_trace,
      hC, hCC]
    rfl
  · change ‖(W : Mat) * (M - Complex.I • C) - B‖ ^ 2 = _
    have hD : (W : Mat) * (M - Complex.I • C) - B = (W : Mat) * (-(Complex.I • C)) := by
      rw [show B = (W : Mat) * M from hWB.symm, ← Matrix.mul_sub, sub_right_comm, sub_self,
        zero_sub]
    rw [hD, frobenius_unitary_mul, norm_neg, norm_smul, Complex.norm_I, one_mul, frobenius_sq_trace,
      hC, hCC]
    rfl

end Papers.LowTotalDegree.BCSHalting.ALTUnitarySplit
