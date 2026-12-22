module
public import Papers.LowTotalDegree.BCSHalting.PolarCornerError
public import PaperLib.Analysis.Matrix.UnitaryPolar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic

/-! Construction of the polar unitary of the compressed corner,
including singular corners; use a full matrix polar factor of the
compression plus identity on the complementary corner. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PolarCornerExistence
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

theorem exists_polar_corner (U : unitary M) (Q : M)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    ∃ V : M, Q * V = V ∧ V * Q = V ∧ Vᴴ * V = Q ∧ V * Vᴴ = Q ∧
      (Vᴴ * (U : M) * Q).PosSemidef ∧ (1 - Vᴴ * (U : M) * Q).PosSemidef := by
  let D : M := 1 - Q
  let B : M := Q * (U : M) * Q
  let F : M := B + D
  have hD : Dᴴ = D := by simp [D, hQ.eq]
  have hDD : D * D = D := by
    unfold D
    simp [sub_mul, mul_sub, hQQ]
  have hQD : Q * D = 0 := by simp [D, mul_sub, hQQ]
  have hDQ : D * Q = 0 := by simp [D, sub_mul, hQQ]
  have hBD : B * D = 0 := by simp [B, Matrix.mul_assoc, hQD]
  have hDB : D * B = 0 := by simp [B, ← Matrix.mul_assoc, hDQ]
  have hBstarD : Bᴴ * D = 0 := by
    have h := congrArg Matrix.conjTranspose hDB
    simpa only [conjTranspose_mul, hD, conjTranspose_zero] using h
  have hDBstar : D * Bᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hBD
    simpa only [conjTranspose_mul, hD, conjTranspose_zero] using h
  have hFD : F * D = D := by simp [F, add_mul, hBD, hDD]
  have hFstarD : Fᴴ * D = D := by simp [F, conjTranspose_add, hD, add_mul, hBstarD, hDD]
  obtain ⟨W, hW, _, _, _⟩ := Matrix.exists_unitary_polar_package F
  let R := CFC.abs F
  have hR : R.PosSemidef := Matrix.posSemidef_abs F
  have hRR : R * R = Fᴴ * F := Matrix.abs_mul_self F
  have hU : (U : M)ᴴ * (U : M) = 1 := Unitary.coe_star_mul_self U
  have hcap : Fᴴ * F ≤ 1 := by
    have hx : 1 - Fᴴ * F = ((U : M) * Q)ᴴ * D * ((U : M) * Q) := by
      have hBB : Bᴴ * B = Q * (U : M)ᴴ * Q * (U : M) * Q := by
        simp only [B, conjTranspose_mul, hQ.eq]
        calc
          _ = Q * (U : M)ᴴ * (Q * Q) * (U : M) * Q := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hQQ]
      unfold F
      rw [conjTranspose_add, hD, add_mul, mul_add, mul_add, hBstarD, hDB, hDD,
        add_zero, zero_add, hBB, conjTranspose_mul, hQ.eq]
      unfold D
      rw [mul_sub, mul_one, sub_mul]
      have hUQ : Q * (U : M)ᴴ * ((U : M) * Q) = Q := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((U : M)ᴴ), hU, one_mul, hQQ]
      rw [hUQ]
      simp only [Matrix.mul_assoc]
      abel
    rw [← sub_nonneg, hx]
    have hDps : D.PosSemidef := by
      have hh := Matrix.posSemidef_conjTranspose_mul_self D
      rwa [hD, hDD] at hh
    exact (hDps.conjTranspose_mul_mul_same _).nonneg
  have hRcap : R ≤ 1 := by
    change CFC.sqrt (star F * F) ≤ 1
    rw [← CFC.sqrt_one (A := M)]
    exact CFC.sqrt_le_sqrt _ _ hcap
  have hRD : R * D = D := by
    have hunit : IsUnit (R + 1) := (Matrix.PosDef.posSemidef_add hR Matrix.PosDef.one).isUnit
    have hzero : (R + 1) * (R * D - D) = 0 := by
      calc
        _ = R * R * D - D := by noncomm_ring
        _ = 0 := by rw [hRR, Matrix.mul_assoc, hFD, hFstarD, sub_self]
    exact sub_eq_zero.mp ((hunit.mul_right_inj).mp (hzero.trans (mul_zero _).symm))
  have hWD : (W : M) * D = D := by
    calc
      (W : M) * D = (W : M) * (R * D) := by rw [hRD]
      _ = D := by rw [← Matrix.mul_assoc, hW, hFD]
  have hWW : (W : M)ᴴ * (W : M) = 1 := Unitary.coe_star_mul_self W
  have hWW' : (W : M) * (W : M)ᴴ = 1 := Unitary.coe_mul_star_self W
  have hWstarD : (W : M)ᴴ * D = D := by
    conv_lhs => rw [← hWD, ← Matrix.mul_assoc, hWW, one_mul]
  have hDW : D * (W : M) = D := by
    simpa only [conjTranspose_mul, hD, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hWstarD
  have hDWstar : D * (W : M)ᴴ = D := by
    simpa only [conjTranspose_mul, hD] using congrArg Matrix.conjTranspose hWD
  have hcomm : (W : M) * Q = Q * (W : M) := by
    have he : Q = 1 - D := by unfold D; abel
    simp [he, mul_sub, sub_mul, hWD, hDW]
  let V : M := (W : M) * Q
  have hQV : Q * V = V := by
    change Q * ((W : M) * Q) = (W : M) * Q
    rw [← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc, hQQ]
  have hVQ : V * Q = V := by
    change (W : M) * Q * Q = (W : M) * Q
    rw [Matrix.mul_assoc, hQQ]
  have hVV : Vᴴ * V = Q := by
    simp only [V, conjTranspose_mul, hQ.eq]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((W : M)ᴴ), hWW, one_mul, hQQ]
  have hVV' : V * Vᴴ = Q := by
    simp only [V, conjTranspose_mul, hQ.eq]
    calc
      _ = ((W : M) * Q) * (W : M)ᴴ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ, ← Matrix.mul_assoc]
      _ = Q := by rw [hcomm, Matrix.mul_assoc, hWW', mul_one]
  have hmod : Vᴴ * (U : M) * Q = Q * R * Q := by
    have hqWstar : Q * (W : M)ᴴ * Q = Q * (W : M)ᴴ := by
      have hcc := congrArg Matrix.conjTranspose hcomm
      simp only [conjTranspose_mul, hQ.eq] at hcc
      calc
        _ = Q * ((W : M)ᴴ * Q) := Matrix.mul_assoc _ _ _
        _ = _ := by rw [← hcc, ← Matrix.mul_assoc, hQQ]
    have hFQ : F * Q = B := by simp [F, add_mul, hDQ, B, Matrix.mul_assoc, hQQ]
    have hstarF : (W : M)ᴴ * F = R := by rw [← hW, ← Matrix.mul_assoc, hWW, one_mul]
    calc
      Vᴴ * (U : M) * Q = Q * (W : M)ᴴ * B := by
        simp only [V, conjTranspose_mul, hQ.eq, B]
        calc
          _ = (Q * (W : M)ᴴ * Q) * (U : M) * Q := by rw [hqWstar]
          _ = _ := by simp only [Matrix.mul_assoc]
      _ = Q * R * Q := by rw [← hFQ, ← Matrix.mul_assoc, Matrix.mul_assoc Q, hstarF]
  refine ⟨V, hQV, hVQ, hVV, hVV', ?_, ?_⟩
  · rw [hmod]
    simpa only [hQ.eq] using hR.mul_mul_conjTranspose_same Q
  · rw [hmod]
    have hdp : D.PosSemidef := by
      have hh := Matrix.posSemidef_conjTranspose_mul_self D
      rwa [hD, hDD] at hh
    have hc : (Q * (1 - R) * Q).PosSemidef := by
      simpa only [hQ.eq] using (sub_nonneg.mpr hRcap).posSemidef.mul_mul_conjTranspose_same Q
    have he : 1 - Q * R * Q = D + Q * (1 - R) * Q := by
      simp only [D, mul_sub, sub_mul, mul_one, hQQ]
      abel
    rw [he]
    exact hdp.add hc

end Papers.LowTotalDegree.BCSHalting.PolarCornerExistence
