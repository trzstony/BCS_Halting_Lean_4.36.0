module

public import Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! Frobenius multiplier estimates from a positive operator bound,
including the bounds required for resolvent commutator products. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventMultiplier

open Matrix ALTProjectionThreshold
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

theorem left_from_gram (X A : Mat) (K : ℝ) (hK : 0 ≤ K)
    (hX : ((K ^ 2) • (1 : Mat) - Xᴴ * X).PosSemidef) :
    ‖X * A‖ ≤ K * ‖A‖ := by
  have hm := (Complex.nonneg_iff.mp (hX.conjTranspose_mul_mul_same A).trace_nonneg).1
  have hGram : Aᴴ * (Xᴴ * X) * A = (X * A)ᴴ * (X * A) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hI : Aᴴ * ((K ^ 2) • (1 : Mat)) * A = (K ^ 2) • (Aᴴ * A) := by
    rw [mul_smul_comm, Matrix.mul_one, smul_mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, hGram, hI, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, Complex.smul_re] at hm
  change 0 ≤ (K ^ 2) * (Matrix.trace (Aᴴ * A)).re -
    (Matrix.trace ((X * A)ᴴ * (X * A))).re at hm
  rw [← frobenius_sq_trace, ← frobenius_sq_trace] at hm
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _)), mul_pow]
  exact sub_nonneg.mp hm

theorem right_from_gram (X A : Mat) (K : ℝ) (hK : 0 ≤ K)
    (hX : ((K ^ 2) • (1 : Mat) - X * Xᴴ).PosSemidef) :
    ‖A * X‖ ≤ K * ‖A‖ := by
  have h := left_from_gram Xᴴ Aᴴ K hK (by simpa only [Matrix.conjTranspose_conjTranspose] using hX)
  rw [← Matrix.conjTranspose_mul, Matrix.frobenius_norm_conjTranspose,
    Matrix.frobenius_norm_conjTranspose] at h
  exact h

theorem gram_of_order_bound (X : Mat) (K : ℝ) (hK : 0 ≤ K)
    (hX : X.PosSemidef) (hxK : X ≤ K • (1 : Mat)) :
    ((K ^ 2) • (1 : Mat) - Xᴴ * X).PosSemidef := by
  let E : Mat := K • 1
  have hComm : Commute E X := by
    change (K • (1 : Mat)) * X = X * (K • (1 : Mat))
    rw [smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one]
  have hPM : Commute (E - X) (E + X) :=
    ((Commute.refl E).add_right hComm).sub_left (hComm.symm.add_right (Commute.refl X))
  have hP : 0 ≤ E + X := add_nonneg (smul_nonneg hK zero_le_one) hX.nonneg
  have hp := Matrix.nonneg_iff_posSemidef.mp (hPM.mul_nonneg (sub_nonneg.mpr hxK) hP)
  have hRewrite : (E - X) * (E + X) = E * E - X * X := by
    simp only [Matrix.sub_mul, Matrix.mul_add, hComm.eq]
    abel
  have he : E * E = (K ^ 2) • (1 : Mat) := by
    simp only [E, smul_mul_smul_comm, Matrix.one_mul, pow_two]
  rw [hRewrite, he] at hp
  rw [hX.isHermitian.eq]
  exact hp

theorem multiplier_of_positive_order (X : Mat) (K : ℝ) (hK : 0 ≤ K)
    (hX : X.PosSemidef) (hxK : X ≤ K • (1 : Mat)) (A : Mat) :
    ‖X * A‖ ≤ K * ‖A‖ ∧ ‖A * X‖ ≤ K * ‖A‖ := by
  have h := gram_of_order_bound X K hK hX hxK
  exact ⟨left_from_gram X A K hK h, right_from_gram X A K hK
    (by simpa only [hX.isHermitian.eq] using h)⟩

end Papers.LowTotalDegree.BCSHalting.ALTResolventMultiplier
