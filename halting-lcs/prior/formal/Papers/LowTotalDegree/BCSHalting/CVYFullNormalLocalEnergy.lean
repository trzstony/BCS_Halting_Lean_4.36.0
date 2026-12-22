module

public import Papers.LowTotalDegree.BCSHalting.CVYFullLocalEnergy
import Mathlib.Tactic

/-! Exact normal-matrix local energy in the CVY walk, including the
generator and midpoint relator specializations. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullNormalLocalEnergy

open Matrix PolarCornerError CVYFullLocalEnergy
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

set_option maxHeartbeats 600000 in
-- Rotate the four factors under trace and evaluate the two squared Frobenius terms.
theorem normal_local_energy (A V : M) (hA : A.IsHermitian) (hV : V * Vᴴ = Vᴴ * V) :
    localEnergy V A = (A * A * (1 - Vᴴ * V)).trace.re +
      (1 / 2) * ‖A * V - V * A‖ ^ 2 := by
  have hAV : ‖A * V‖ ^ 2 = (A * A * (Vᴴ * V)).trace.re := by
    rw [norm_sq_gram, Matrix.conjTranspose_mul, hA.eq]
    calc
      _ = (Vᴴ * (A * A * V)).trace.re := by congr 2; noncomm_ring
      _ = ((A * A * V) * Vᴴ).trace.re := by rw [Matrix.trace_mul_comm]
      _ = _ := by rw [Matrix.mul_assoc (A * A), hV]
  have hVA : ‖V * A‖ ^ 2 = (A * A * (Vᴴ * V)).trace.re := by
    rw [norm_sq_gram, Matrix.conjTranspose_mul, hA.eq]
    calc
      _ = ((A * (Vᴴ * V)) * A).trace.re := by congr 2; noncomm_ring
      _ = (A * (A * (Vᴴ * V))).trace.re := by rw [Matrix.trace_mul_comm]
      _ = _ := by rw [Matrix.mul_assoc]
  have hCross : (A * (V * A * Vᴴ)).trace = (A * (Vᴴ * A * V)).trace := by
    calc
      _ = ((A * V) * (A * Vᴴ)).trace := by congr 1; noncomm_ring
      _ = ((A * Vᴴ) * (A * V)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by congr 1; noncomm_ring
  have hM : ‖A * V - V * A‖ ^ 2 =
      2 * (A * A * (Vᴴ * V)).trace.re - 2 * (A * (Vᴴ * A * V)).trace.re := by
    rw [square_difference, hAV, hVA, Matrix.conjTranspose_mul, hA.eq]
    simp only [Matrix.mul_assoc]
    ring
  rw [hM, localEnergy, localMap_apply, hA.eq]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Complex.sub_re, Complex.add_re,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hh := congrArg Complex.re hCross
  -- After distributing the scalar, the crossed traces agree by cyclicity.
  simp only [Matrix.mul_assoc] at hh ⊢
  rw [hh]
  ring

theorem unitary_local_energy (A : M) (hA : A.IsHermitian) (U : unitary M) :
    localEnergy (U : M) A = (1 / 2) * ‖A * (U : M) - (U : M) * A‖ ^ 2 := by
  have h₁ : (U : M)ᴴ * (U : M) = 1 := Unitary.star_mul_self_of_mem U.property
  have h₂ : (U : M) * (U : M)ᴴ = 1 := Unitary.mul_star_self_of_mem U.property
  rw [normal_local_energy A (U : M) hA (h₂.trans h₁.symm), h₁, sub_self,
    Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, zero_add]

def relatorHalf (U : unitary M) : M := (1 / 2 : ℝ) • (1 + (U : M))

theorem relatorHalf_normal (U : unitary M) :
    relatorHalf U * (relatorHalf U)ᴴ = (relatorHalf U)ᴴ * relatorHalf U := by
  have h₁ : (U : M)ᴴ * (U : M) = 1 := Unitary.star_mul_self_of_mem U.property
  have h₂ : (U : M) * (U : M)ᴴ = 1 := Unitary.mul_star_self_of_mem U.property
  simp only [relatorHalf, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, h₁, h₂]
  congr 1
  abel

theorem relatorHalf_slack (U : unitary M) :
    1 - (relatorHalf U)ᴴ * relatorHalf U =
      (1 / 4 : ℝ) • (((U : M) - 1)ᴴ * ((U : M) - 1)) := by
  have h₁ : (U : M)ᴴ * (U : M) = 1 := Unitary.star_mul_self_of_mem U.property
  simp only [relatorHalf, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_one, h₁]
  module

theorem relatorHalf_contracts (U : unitary M) :
    (1 - (relatorHalf U)ᴴ * relatorHalf U).PosSemidef ∧
      (1 - relatorHalf U * (relatorHalf U)ᴴ).PosSemidef := by
  have h : (1 - (relatorHalf U)ᴴ * relatorHalf U).PosSemidef := by
    rw [relatorHalf_slack]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  exact ⟨h, (relatorHalf_normal U).symm ▸ h⟩

theorem relator_local_energy (A : M) (hA : A.IsHermitian) (U : unitary M) :
    localEnergy (relatorHalf U) A =
      (1 / 4) * ‖((U : M) - 1) * A‖ ^ 2 +
        (1 / 2) * ‖A * relatorHalf U - relatorHalf U * A‖ ^ 2 := by
  let J := (U : M) - 1
  have hJ : (Jᴴ * J * (A * A)).trace.re = ‖J * A‖ ^ 2 := by
    rw [norm_sq_gram, Matrix.conjTranspose_mul, hA.eq]
    calc
      _ = ((Jᴴ * J * A) * A).trace.re := by congr 2; noncomm_ring
      _ = (A * (Jᴴ * J * A)).trace.re := by rw [Matrix.trace_mul_comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [normal_local_energy A _ hA (relatorHalf_normal U), relatorHalf_slack, Matrix.mul_smul,
    Matrix.trace_smul, Complex.smul_re, Matrix.trace_mul_comm (A * A), hJ]
  rfl

end Papers.LowTotalDegree.BCSHalting.CVYFullNormalLocalEnergy
