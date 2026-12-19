module

public import Papers.LowTotalDegree.BCSHalting.ALTPositiveResolventSteps
public import Papers.LowTotalDegree.BCSHalting.ALTResolventDissipation
public import Papers.LowTotalDegree.BCSHalting.ALTResolventPotentialDerivative
import Mathlib.Tactic

/-! Actual matrix dissipative derivative inequality for ALT Lemma 3.2.
The factor 2 form of the off-diagonal bound suffices for an absolute
constant in the resolvent estimate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventDifferentialBound

open Matrix ALTResolventAlgebra ALTResolventDissipation ALTProjectionThreshold
open ALTResolventPotentialDerivative ALTPositiveResolventSteps SlofstraSixRows
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ
local notation "comm" => ALTResolventAlgebra.commutator

theorem resolvent_path_eq (lam : ℝ) (S F : Mat) (t : ℝ) :
    ALTResolventDerivative.resolvent lam S F t =
      ALTPositiveResolventSteps.resolvent lam (S + t • F) := by
  unfold ALTResolventDerivative.resolvent ALTPositiveResolventSteps.resolvent
    ALTResolventDerivative.affine shift
  rw [add_assoc]

theorem trace_gram_lower (B Y : Mat) (lam : ℝ) (h : (B - lam • (1 : Mat)).PosSemidef) :
    lam * ‖Y‖ ^ 2 ≤ (Matrix.trace (Yᴴ * B * Y)).re := by
  have htr := (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same Y).trace_nonneg).1
  have hI : Yᴴ * (lam • (1 : Mat)) * Y = lam • (Yᴴ * Y) := by
    rw [mul_smul_comm, Matrix.mul_one, smul_mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, hI, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
    Complex.smul_re, ← frobenius_sq_trace] at htr
  exact sub_nonneg.mp htr

def zNorm (lam : ℝ) (S F u : Mat) (t : ℝ) : ℝ :=
  ‖comm u (ALTResolventDerivative.resolvent lam S F t) * F‖

def errorNorm (u F : Mat) : ℝ := ‖comm u F‖

theorem drift_le (lam : ℝ) (hL : 0 < lam) (S F u : Mat) (hS : S.PosSemidef)
    (hF : F.PosSemidef) (hF₂ : F * F = F) (hu : uᴴ = u) (hu₂ : u * u = 1) (t : ℝ) (ht : 0 ≤ t) :
    potentialDrift lam S F u t ≤ (2 / lam) * errorNorm u F ^ 2 -
      (lam / 2) * zNorm lam S F u t ^ 2 := by
  let A := ALTResolventDerivative.affine lam S F t
  let D := ALTResolventDerivative.resolvent lam S F t
  let B := u * A * u
  let E := u * D * u
  let K := D - E
  have hSf := hS.add (hF.smul ht)
  have hAD : A * D = 1 := by
    change (lam • 1 + S + t • F) * ALTResolventDerivative.resolvent lam S F t = 1
    rw [add_assoc, resolvent_path_eq]
    exact mul_resolvent lam hL _ hSf
  have hDA : D * A = 1 := by
    change ALTResolventDerivative.resolvent lam S F t * (lam • 1 + S + t • F) = 1
    rw [add_assoc, resolvent_path_eq]
    exact resolvent_mul lam hL _ hSf
  have hD : Dᴴ = D := by
    change (ALTResolventDerivative.resolvent lam S F t)ᴴ =
      ALTResolventDerivative.resolvent lam S F t
    rw [resolvent_path_eq]
    exact (Matrix.nonneg_iff_posSemidef.mp (resolvent_nonneg lam hL _ hSf)).isHermitian.eq
  have hBE : B * E = 1 := by
    calc
      _ = u * A * (u * u) * D * u := by unfold B E; noncomm_ring
      _ = _ := by rw [hu₂, Matrix.mul_one, Matrix.mul_assoc u A D, hAD, Matrix.mul_one, hu₂]
  have hEB : E * B = 1 := by
    calc
      _ = u * D * (u * u) * A * u := by unfold B E; noncomm_ring
      _ = _ := by rw [hu₂, Matrix.mul_one, Matrix.mul_assoc u D A, hDA, Matrix.mul_one, hu₂]
  have hBI : (B - lam • (1 : Mat)).PosSemidef := by
    have h := hSf.mul_mul_conjTranspose_same u
    rw [hu] at h
    have hExpand : B = lam • (1 : Mat) + u * (S + t • F) * u := by
      unfold B A ALTResolventDerivative.affine
      rw [add_assoc, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc,
        Matrix.mul_one, hu₂]
    rw [hExpand, add_sub_cancel_left]
    exact h
  have hK : K = u * comm u D := (ALTResolventAlgebra.involution_commutator u D hu₂).symm
  let v : unitary Mat := ⟨u, Unitary.mem_iff.mpr ⟨by rw [show star u = u from hu, hu₂],
    by rw [show star u = u from hu, hu₂]⟩⟩
  have hNorm : ‖K * F‖ = zNorm lam S F u t := by
    rw [hK, Matrix.mul_assoc]
    exact frobenius_unitary_mul v _
  have hGt := trace_gram_lower B (K * F) lam hBI
  rw [hNorm] at hGt
  have hCross := off_diagonal_cauchy u F D hu hF.isHermitian.eq hF₂ hD
  have hC : - (Matrix.trace ((comm u F)ᴴ * comm u D)).re ≤
      2 * errorNorm u F * zNorm lam S F u t := (neg_le_abs _).trans hCross
  have hDrift : potentialDrift lam S F u t =
      -(Matrix.trace ((comm u F)ᴴ * comm u D)).re -
        (Matrix.trace ((K * F)ᴴ * B * (K * F))).re := by
    have he : (Matrix.trace (F * u * D * u)).re = (Matrix.trace (F * E)).re := by
      simp only [E, Matrix.mul_assoc]
    have hb : (Matrix.trace (F * D * B * D)).re =
        (Matrix.trace (F * D * (u * A * u) * D)).re := rfl
    change (Matrix.trace (F * u * D * u)).re - (Matrix.trace (F * D * (u * A * u) * D)).re = _
    rw [he, ← hb]
    exact drift_identity u F D B E hu hu₂ hF.isHermitian.eq hF₂ hD rfl hBE hEB
  rw [hDrift]
  let z := zNorm lam S F u t
  let e := errorNorm u F
  have hY : 2 * e * z ≤ (2 / lam) * e ^ 2 + (lam / 2) * z ^ 2 := by
    have hP : (2 * e * z) * lam ≤ 2 * e ^ 2 + lam ^ 2 / 2 * z ^ 2 := by
      nlinarith only [sq_nonneg (lam * z - 2 * e)]
    apply (mul_le_mul_iff_right₀ hL).mp
    convert hP using 1 <;> field_simp
  linarith

end Papers.LowTotalDegree.BCSHalting.ALTResolventDifferentialBound
