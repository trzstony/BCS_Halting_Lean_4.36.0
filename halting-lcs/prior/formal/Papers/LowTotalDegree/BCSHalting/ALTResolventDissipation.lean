module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventPotential
public import Papers.LowTotalDegree.RevisedTensor.EnvelopeCost
import Mathlib.Tactic

/-! Exact dissipation identity and the Hilbert--Schmidt off-diagonal
bound for the involutive-unitary case of ALT Lemma 3.2. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventDissipation

open Matrix ALTProjectionThreshold
open Papers.LowTotalDegree.RevisedTensor (weighted_trace_cauchy rectSquare)
open scoped Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ
local notation "comm" => ALTResolventAlgebra.commutator

theorem trace_cauchy (A B : Mat) : |(Matrix.trace (Aᴴ * B)).re| ≤ ‖A‖ * ‖B‖ := by
  have h (B : Mat) : (Matrix.trace (Aᴴ * B)).re ≤ ‖A‖ * ‖B‖ := by
    have hw := weighted_trace_cauchy (fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one)
      (fun _ (_ : Unit) => A) (fun _ (_ : Unit) => B)
    simpa [rectSquare, ← frobenius_sq_trace, Real.sqrt_sq (norm_nonneg A),
      Real.sqrt_sq (norm_nonneg B)] using hw
  rw [abs_le]
  refine ⟨?_, h B⟩
  have hB := h (-B)
  simp only [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, norm_neg] at hB
  linarith

theorem skew_commutator (u A : Mat) (hu : uᴴ = u) (hA : Aᴴ = A) :
    (comm u A)ᴴ = -comm u A := by
  simp only [ALTResolventAlgebra.commutator, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, hu, hA]
  abel

theorem off_diagonal_trace_pair (u F D : Mat) (hu : uᴴ = u) (hF : Fᴴ = F)
    (hF₂ : F * F = F) (hD : Dᴴ = D) :
    (Matrix.trace ((comm u F)ᴴ * comm u D)).re =
      2 * (Matrix.trace ((comm u F)ᴴ * (comm u D * F))).re := by
  let B := comm u F
  let C := comm u D
  have hB : Bᴴ = -B := skew_commutator u F hu hF
  have hC : Cᴴ = -C := skew_commutator u D hu hD
  have hBs : B = -Bᴴ := by rw [hB, neg_neg]
  have hOff : Bᴴ = F * Bᴴ + Bᴴ * F := by
    change (comm u F)ᴴ = F * (comm u F)ᴴ + (comm u F)ᴴ * F
    simp only [ALTResolventAlgebra.commutator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      hu, hF, Matrix.mul_sub, Matrix.sub_mul]
    rw [← Matrix.mul_assoc F F u, hF₂, Matrix.mul_assoc u F F, hF₂,
      ← Matrix.mul_assoc F u F]
    abel
  have hL : Matrix.trace (F * Bᴴ * C) = Matrix.trace (Bᴴ * (C * F)) := by
    rw [Matrix.mul_assoc F, Matrix.trace_mul_comm F, Matrix.mul_assoc]
  have hR : (Matrix.trace (Bᴴ * F * C)).re = (Matrix.trace (Bᴴ * (C * F))).re := by
    have hstar : (Bᴴ * F * C)ᴴ = C * (F * Bᴴ) := by
      calc
        _ = Cᴴ * (F * B) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hF]
        _ = (-C) * (F * (-Bᴴ)) := congrArg₂ (· * ·) hC (congrArg (F * ·) hBs)
        _ = _ := by rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have he : (Matrix.trace (Bᴴ * F * C)).re = (Matrix.trace ((Bᴴ * F * C)ᴴ)).re := by
      rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [he, hstar, Matrix.trace_mul_comm C, hL]
  change (Matrix.trace (Bᴴ * C)).re = 2 * (Matrix.trace (Bᴴ * (C * F))).re
  conv_lhs => rw [hOff, Matrix.add_mul, Matrix.trace_add, Complex.add_re, hL, hR]
  ring

theorem off_diagonal_cauchy (u F D : Mat) (hu : uᴴ = u) (hF : Fᴴ = F)
    (hF₂ : F * F = F) (hD : Dᴴ = D) :
    |(Matrix.trace ((comm u F)ᴴ * comm u D)).re| ≤ 2 * ‖comm u F‖ * ‖comm u D * F‖ := by
  rw [off_diagonal_trace_pair u F D hu hF hF₂ hD, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (trace_cauchy _ _) (by norm_num)

theorem drift_identity (u F D B E : Mat) (hu : uᴴ = u) (hu₂ : u * u = 1)
    (hF : Fᴴ = F) (hF₂ : F * F = F) (hD : Dᴴ = D) (hE : E = u * D * u)
    (hBE : B * E = 1) (hEB : E * B = 1) :
    (Matrix.trace (F * E)).re - (Matrix.trace (F * D * B * D)).re =
      -(Matrix.trace ((comm u F)ᴴ * comm u D)).re -
      (Matrix.trace (((D - E) * F)ᴴ * B * ((D - E) * F))).re := by
  let K := D - E
  have hE' : Eᴴ = E := by
    rw [hE, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hu, hD]
    simp only [Matrix.mul_assoc]
  have hK : Kᴴ = K := by simp only [K, Matrix.conjTranspose_sub, hD, hE']
  have hDexp : D * B * D = E + K + K + K * B * K :=
    ALTResolventAlgebra.reexpansion B D E hBE hEB
  have hTrace : (Matrix.trace (F * D * B * D)).re =
      (Matrix.trace (F * E)).re + 2 * (Matrix.trace (F * K)).re +
        (Matrix.trace (F * (K * B * K))).re := by
    have he : F * D * B * D = F * (D * B * D) := by simp only [Matrix.mul_assoc]
    rw [he, hDexp]
    simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    ring
  have hOff : (Matrix.trace ((comm u F)ᴴ * comm u D)).re =
      2 * (Matrix.trace (F * K)).re := by
    rw [ALTResolventAlgebra.trace_offDiagonal u F D hu hF hu₂]
    have he : D - u * D * u = K := congrArg (D - ·) hE.symm
    rw [he]
    norm_num [Complex.mul_re]
  have hGram : Matrix.trace ((K * F)ᴴ * B * (K * F)) =
      Matrix.trace (F * (K * B * K)) := by
    rw [Matrix.conjTranspose_mul, hF, hK]
    have he : F * K * B * (K * F) = (F * (K * B * K)) * F := by noncomm_ring
    rw [he, Matrix.trace_mul_comm _ F, ← Matrix.mul_assoc, hF₂]
  change _ = -_ - (Matrix.trace ((K * F)ᴴ * B * (K * F))).re
  rw [hTrace, hOff, hGram]
  ring

end Papers.LowTotalDegree.BCSHalting.ALTResolventDissipation
