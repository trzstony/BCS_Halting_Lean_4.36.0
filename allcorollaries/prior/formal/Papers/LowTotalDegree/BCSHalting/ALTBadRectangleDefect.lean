module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventDissipation
public import Papers.LowTotalDegree.BCSHalting.ALTActualSymmetricPower
import Mathlib.Tactic

/-! Turning a clipped eigenmatrix into a detectable idempotence defect.
The local contribution has the literal ALT denominator 32. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTBadRectangleDefect

open Matrix ALTActualSymmetricPower ALTResolventDissipation ALTProjectionThreshold
open scoped Matrix.Norms.Frobenius

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

def rInner (A B : M) : ℝ := (traceInner A B).re

omit [DecidableEq d] in
theorem rInner_smul_left (r : ℝ) (A B : M) : rInner (r • A) B = r * rInner A B := by
  simp only [rInner, traceInner, Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

omit [DecidableEq d] in
theorem rInner_sub_right (A B C : M) : rInner A (B - C) = rInner A B - rInner A C := by
  simp only [rInner, traceInner, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

omit [DecidableEq d] in
theorem rInner_smul_right (r : ℝ) (A B : M) : rInner A (r • B) = r * rInner A B := by
  simp only [rInner, traceInner, mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

theorem clipped_inner_lower (v B : M) (R : ℝ)
    (hClip : ‖v - R • B‖ ^ 2 ≤ ‖v‖ ^ 2 / 4) :
    ‖v‖ ^ 2 / 2 ≤ R * rInner v B := by
  have hClip' : ‖v - R • B‖ ≤ ‖v‖ / 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hCS : |rInner v (v - R • B)| ≤ ‖v‖ * ‖v - R • B‖ := trace_cauchy _ _
  have hRe := (le_abs_self _).trans (hCS.trans
    (mul_le_mul_of_nonneg_left hClip' (norm_nonneg v)))
  rw [rInner_sub_right, rInner_smul_right, show rInner v v = ‖v‖ ^ 2 from
    (frobenius_sq_trace v).symm] at hRe
  nlinarith only [hRe]

theorem defect_from_eigen_clip (F : M →ₗ[ℂ] M) (v B : M) (lam R : ℝ)
    (hLam : lam ≤ 1) (hR : 0 < R) (hv : v ≠ 0)
    (hSym : ∀ A C, traceInner A (F C) = traceInner (F A) C)
    (hEig : F v = lam • v) (hClip : ‖v - R • B‖ ^ 2 ≤ ‖v‖ ^ 2 / 4) :
    ‖v‖ ^ 2 * lam ^ 2 * (1 - lam) ^ 2 / (4 * R ^ 2) ≤ ‖F (F B) - F B‖ ^ 2 := by
  have hV : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t := rInner v B
  have hLo : ‖v‖ ^ 2 / 2 ≤ R * t := clipped_inner_lower v B R hClip
  have ht : 0 ≤ t := (mul_nonneg_iff_of_pos_left hR).mp
    ((by positivity : 0 ≤ ‖v‖ ^ 2 / 2).trans hLo)
  have hSymR (A C : M) : rInner A (F C) = rInner (F A) C := congrArg Complex.re (hSym A C)
  have he : rInner v (F (F B) - F B) = (lam * (lam - 1)) * t := by
    rw [rInner_sub_right, hSymR v (F B), hEig, rInner_smul_left, hSymR, hEig, rInner_smul_left]
    change lam * (lam * t) - lam * t = _
    ring
  have hCS : |rInner v (F (F B) - F B)| ≤ ‖v‖ * ‖F (F B) - F B‖ := trace_cauchy _ _
  rw [he, abs_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr hLam), abs_of_nonneg ht, neg_sub] at hCS
  have hh : |lam| * (1 - lam) * (‖v‖ ^ 2 / 2) ≤ R * (‖v‖ * ‖F (F B) - F B‖) := by
    calc
      _ ≤ |lam| * (1 - lam) * (R * t) :=
        mul_le_mul_of_nonneg_left hLo (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hLam))
      _ = R * (|lam| * (1 - lam) * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCS hR.le
  have hStrong : |lam| * (1 - lam) * ‖v‖ / (2 * R) ≤ ‖F (F B) - F B‖ := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * R)).mpr
    apply le_of_mul_le_mul_right (a := ‖v‖ / 2) _ (by positivity)
    calc
      _ = |lam| * (1 - lam) * (‖v‖ ^ 2 / 2) := by ring
      _ ≤ _ := hh
      _ = _ := by ring
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ |lam| * (1 - lam) * ‖v‖ / (2 * R))
    hStrong 2
  rw [div_pow, mul_pow, mul_pow, sq_abs] at hs
  exact (by
    convert hs using 1
    ring)

end Papers.LowTotalDegree.BCSHalting.ALTBadRectangleDefect
