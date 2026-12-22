module

public import Papers.LowTotalDegree.BCSHalting.ALTPositiveResolventSteps
public import Papers.LowTotalDegree.BCSHalting.ALTResolventMultiplier
public import Papers.LowTotalDegree.BCSHalting.ALTNormalizedCoarea
import Mathlib.Tactic

/-! Prior-overlap estimate for the positive resolvent increments in
ALT Lemma 3.3, before the common-threshold energy argument. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventOverlap

open Matrix ALTPositiveResolventSteps ALTResolventMultiplier ALTNormalizedCoarea
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ
local notation "rslv" => ALTPositiveResolventSteps.resolvent

theorem inverse_posDef_le_one (B : Mat) (hB : B.PosDef) (h : 1 ≤ B) :
    Ring.inverse B ≤ 1 := by
  obtain ⟨u, hu⟩ := hB.isUnit
  have hb : ((1 : Matˣ) : Mat) ≤ (u : Mat) := by rw [Units.val_one, hu]; exact h
  have hh := CStarAlgebra.inv_le_inv (a := (1 : Matˣ)) (b := u)
    (show (0 : Mat) ≤ (1 : Mat) from zero_le_one) hb
  rw [← hu, Ring.inverse_unit]
  simpa only [inv_one, Units.val_one] using hh

theorem increment_majorant (lam : ℝ) (hL : 0 < lam) (S F : Mat) (hS : S.PosSemidef)
    (hF : F.PosSemidef) (hF₂ : F * F = F) :
    increment lam S F ≤ lam • (rslv lam S * F * rslv lam S) := by
  let R := rslv lam S
  let H := 1 + F * R * F
  have hR := Matrix.nonneg_iff_posSemidef.mp (resolvent_nonneg lam hL S hS)
  have hRev : (F * R * F).PosSemidef := by
    simpa only [hF.isHermitian.eq] using hR.conjTranspose_mul_mul_same F
  have hH : H.PosDef := Matrix.PosDef.one.add_posSemidef hRev
  have hHinv : (1 - Ring.inverse H).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr
      (inverse_posDef_le_one H hH (le_add_of_nonneg_right hRev.nonneg)))
  have hNonneg := (hHinv.conjTranspose_mul_mul_same (F * R)).nonneg
  have he : (F * R)ᴴ * (1 - Ring.inverse H) * (F * R) =
      R * F * R - R * F * Ring.inverse H * F * R := by
    rw [Matrix.conjTranspose_mul, hF.isHermitian.eq, hR.isHermitian.eq]
    have hA : R * F * (1 - Ring.inverse H) * (F * R) =
        R * (F * F) * R - R * F * Ring.inverse H * F * R := by noncomm_ring
    rw [hA, hF₂]
  rw [he] at hNonneg
  rw [increment_woodbury lam hL S F hS hF hF₂]
  exact smul_le_smul_of_nonneg_left (sub_nonneg.mp hNonneg) hL.le

omit [DecidableEq n] in
theorem trace_mono_real {A B : Mat} (h : A ≤ B) : (Matrix.trace A).re ≤ (Matrix.trace B).re := by
  have hp := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have hh := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re] at hh
  exact sub_nonneg.mp hh

theorem overlap_trace_bound (lam : ℝ) (hL : 0 < lam) (S F : Mat) (hS : S.PosSemidef)
    (hF : F.PosSemidef) (hF₂ : F * F = F) :
    normalizedTrace (S * S * increment lam S F) ≤ lam * normalizedTrace F := by
  let R := rslv lam S
  let C := S * R
  let D := increment lam S F
  have hR := Matrix.nonneg_iff_posSemidef.mp (resolvent_nonneg lam hL S hS)
  have hC : C = 1 - lam • R := by
    have he := mul_resolvent lam hL S hS
    change (lam • (1 : Mat) + S) * R = 1 at he
    rw [Matrix.add_mul, smul_mul_assoc, Matrix.one_mul] at he
    change S * R = 1 - lam • R
    rw [← he, add_sub_cancel_left]
  have hC' : R * S = C := by
    have he := resolvent_mul lam hL S hS
    change R * (lam • (1 : Mat) + S) = 1 at he
    rw [Matrix.mul_add, mul_smul_comm, Matrix.mul_one] at he
    rw [hC, ← he, add_sub_cancel_left]
  have hClo : C.PosSemidef := by
    rw [hC]
    apply Matrix.nonneg_iff_posSemidef.mp
    apply sub_nonneg.mpr
    have hTop := resolvent_antitone lam hL 0 S Matrix.PosSemidef.zero hS hS.nonneg
    calc
      _ ≤ lam • rslv lam 0 := smul_le_smul_of_nonneg_left hTop hL.le
      _ = 1 := by rw [resolvent_zero lam hL, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hChi : C ≤ 1 := by rw [hC]; exact sub_le_self _ (smul_nonneg hL.le hR.nonneg)
  have hCC' : (1 - C * C).PosSemidef := by
    simpa only [one_pow, one_smul, hClo.isHermitian.eq] using
      gram_of_order_bound C 1 zero_le_one hClo (by simpa only [one_smul] using hChi)
  have hD : D ≤ lam • (R * F * R) := increment_majorant lam hL S F hS hF hF₂
  have hDiff := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hD)).conjTranspose_mul_mul_same S
  have hTr : (Matrix.trace (S * S * D)).re ≤ lam * (Matrix.trace (C * F * C)).re := by
    have hh := (Complex.nonneg_iff.mp hDiff.trace_nonneg).1
    rw [hS.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hh
    have he : S * (lam • (R * F * R)) * S = lam • (C * F * C) := by
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      calc
        _ = (S * R) * F * (R * S) := by noncomm_ring
        _ = _ := by rw [hC']
    have hf : Matrix.trace (S * D * S) = Matrix.trace (S * S * D) := by
      rw [Matrix.trace_mul_comm (S * D) S, ← Matrix.mul_assoc]
    rw [he, hf, Matrix.trace_smul, Complex.smul_re] at hh
    exact sub_nonneg.mp hh
  have hbound : (Matrix.trace (C * F * C)).re ≤ (Matrix.trace F).re := by
    have hp := hCC'.conjTranspose_mul_mul_same F
    have hh := (Complex.nonneg_iff.mp hp.trace_nonneg).1
    rw [hF.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hF₂, Matrix.trace_sub,
      Complex.sub_re] at hh
    have he : Matrix.trace (F * (C * C) * F) = Matrix.trace (C * F * C) := by
      rw [Matrix.trace_mul_comm (F * (C * C)) F, ← Matrix.mul_assoc, hF₂,
        ← Matrix.mul_assoc, Matrix.trace_mul_comm (F * C) C]
      simp only [Matrix.mul_assoc]
    rw [he] at hh
    exact sub_nonneg.mp hh
  unfold normalizedTrace
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hTr.trans (mul_le_mul_of_nonneg_left hbound hL.le))
    (by positivity)

end Papers.LowTotalDegree.BCSHalting.ALTResolventOverlap
