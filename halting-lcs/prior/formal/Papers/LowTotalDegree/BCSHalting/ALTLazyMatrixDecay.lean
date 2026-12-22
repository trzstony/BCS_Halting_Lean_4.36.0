module

public import Papers.LowTotalDegree.BCSHalting.ALTBlockSmoothingProperties
public import Papers.LowTotalDegree.BCSHalting.ALTTracialEnergy
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! Direct Frobenius decay for the actual finite lazy operator. Averaging
the midpoints and applying the parallelogram identity bypasses a second
functional-calculus model for the coordinate smoothing matrices. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTLazyMatrixDecay

open Matrix Finset ALTMatrixSmoothing ALTHermitianCoarea ALTTracialEnergy
open ALTNormalizedCoarea ALTMatrixCoarea SlofstraSixRows
open scoped Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ

theorem frobenius_parallelogram (X Y : M) :
    ‖X + Y‖ ^ 2 + ‖X - Y‖ ^ 2 = 2 * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
  have h := parallelogram_law_with_norm ℂ (EffectiveMatrixSOS.vec X) (EffectiveMatrixSOS.vec Y)
  simpa only [← map_add, ← map_sub, EffectiveMatrixSOS.norm_vec] using h

theorem inverse_conj_distance (u : unitary M) (X : M) :
    ‖conjMap (star u) X - X‖ = ‖conjMap u X - X‖ := by
  rw [← comm_norm_eq_conj, ← comm_norm_eq_conj]
  let A := ((star u : unitary M) : M) * X - X * ((star u : unitary M) : M)
  have hu₁ : (u : M) * star (u : M) = 1 := by
    rw [← Unitary.coe_star]
    exact Unitary.coe_mul_star_self u
  have hu₂ : star (u : M) * (u : M) = 1 := by
    rw [← Unitary.coe_star]
    exact Unitary.coe_star_mul_self u
  have hA : (u : M) * A * (u : M) = X * (u : M) - (u : M) * X := by
    unfold A
    rw [Unitary.coe_star, Matrix.mul_sub, Matrix.sub_mul,
      ← Matrix.mul_assoc (u : M) (star (u : M)) X, hu₁, Matrix.one_mul]
    rw [← Matrix.mul_assoc (u : M) X (star (u : M)),
      Matrix.mul_assoc ((u : M) * X) (star (u : M)) (u : M), hu₂, Matrix.mul_one]
  calc
    ‖A‖ = ‖(u : M) * A * (u : M)‖ := by
      rw [frobenius_mul_unitary, frobenius_unitary_mul]
    _ = _ := by rw [hA, norm_sub_rev]

def pair (U : k → unitary M) (j : k × Bool) : unitary M :=
  if j.2 then U j.1 else star (U j.1)

theorem transition_sum_midpoints (U : k → unitary M) (X : M) :
    transition U X =
      (4 * (Fintype.card k : ℝ))⁻¹ •
        ∑ j : k × Bool, (X + conjMap (pair U j) X) := by
  have hk : (Fintype.card k : ℝ) ≠ 0 := by positivity
  have hS : (∑ j : k × Bool, X) = (2 * (Fintype.card k : ℝ)) • X := by
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat, ← Nat.cast_smul_eq_nsmul ℝ, mul_comm]
  rw [transition_apply]
  conv_rhs => rw [sum_add_distrib, hS, smul_add, smul_smul]
  have hh : (4 * (Fintype.card k : ℝ))⁻¹ * (2 * (Fintype.card k : ℝ)) = 1 / 2 := by
    field_simp; norm_num
  rw [hh]
  rw [Fintype.sum_prod_type]
  congr 2
  apply Finset.sum_congr rfl
  intro g _
  simp [pair]

theorem transition_decay (U : k → unitary M) (X : M) :
    ‖transition U X‖ ^ 2 ≤ ‖X‖ ^ 2 - energy U X / (4 * (Fintype.card k : ℝ)) := by
  let h : ℝ := Fintype.card k
  have hh : 0 < h := by dsimp [h]; positivity
  let Z (j : k × Bool) := X + conjMap (pair U j) X
  have hZ (j : k × Bool) :
      ‖Z j‖ ^ 2 = 4 * ‖X‖ ^ 2 - ‖conjMap (U j.1) X - X‖ ^ 2 := by
    have hN : ‖conjMap (pair U j) X‖ = ‖X‖ := basis_norm _ _
    have hD : ‖X - conjMap (pair U j) X‖ = ‖conjMap (U j.1) X - X‖ := by
      rw [norm_sub_rev]
      cases j with
      | mk g b =>
        cases b <;> simp [pair, inverse_conj_distance]
    have hp := frobenius_parallelogram X (conjMap (pair U j) X)
    rw [hN, hD] at hp
    change ‖Z j‖ ^ 2 + _ = _ at hp
    linarith only [hp]
  have hSum :
      (∑ j, ‖Z j‖ ^ 2) = 2 * (4 * h * ‖X‖ ^ 2 - energy U X) := by
    simp_rw [hZ]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simp_rw [← two_mul, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    simp_rw [← comm_norm_eq_conj]
    unfold energy h
    ring
  have hSq := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ Z) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖Z j‖))
  simp only [card_univ, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at hSq
  rw [hSum] at hSq
  rw [transition_sum_midpoints, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
  change (4 * h)⁻¹ ^ 2 * ‖∑ j, Z j‖ ^ 2 ≤ ‖X‖ ^ 2 - energy U X / (4 * h)
  have hM := mul_le_mul_of_nonneg_left hSq (sq_nonneg ((4 * h)⁻¹))
  exact hM.trans_eq (by change (4 * h)⁻¹ ^ 2 * (h * 2 * _) = _; field_simp; ring)

end Papers.LowTotalDegree.BCSHalting.ALTLazyMatrixDecay
