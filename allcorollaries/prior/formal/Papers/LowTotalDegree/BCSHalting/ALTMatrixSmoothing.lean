module

public import Papers.LowTotalDegree.BCSHalting.ALTGoodCorner
import Mathlib.Tactic

/-! The genuine coordinate lazy symmetric conjugation operators.
Every smoothing power preserves positive matrices and normalized trace. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTMatrixSmoothing

open Matrix Finset ALTHermitianCoarea ALTMaximalBadFamily ALTNormalizedCoarea
open scoped ComplexOrder

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]

def conjMap (u : unitary (M n)) : M n →ₗ[ℂ] M n where
  toFun := basis u
  map_add' x y := (basis u).map_add x y
  map_smul' c x := map_smul (basis u).toAlgEquiv c x

theorem conjMap_apply (u : unitary (M n)) (X : M n) :
    conjMap u X = (u : M n) * X * (u : M n)ᴴ := rfl

def transition (U : k → unitary (M n)) : M n →ₗ[ℂ] M n :=
  (1 / 2 : ℝ) • LinearMap.id +
    (4 * (Fintype.card k : ℝ))⁻¹ • ∑ g, (conjMap (U g) + conjMap (star (U g)))

theorem transition_apply (U : k → unitary (M n)) (X : M n) :
    transition U X = (1 / 2 : ℝ) • X +
      (4 * (Fintype.card k : ℝ))⁻¹ • ∑ g, (conjMap (U g) X + conjMap (star (U g)) X) := by
  simp only [transition, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sum_apply]

theorem conjMap_pos (u : unitary (M n)) (X : M n) (hx : X.PosSemidef) :
    (conjMap u X).PosSemidef := hx.mul_mul_conjTranspose_same (u : M n)

theorem transition_pos (U : k → unitary (M n)) (X : M n) (hx : X.PosSemidef) :
    (transition U X).PosSemidef := by
  rw [transition_apply]
  exact (hx.smul (by norm_num)).add ((posSemidef_sum _ fun g _ =>
    (conjMap_pos (U g) X hx).add (conjMap_pos (star (U g)) X hx)).smul (by positivity))

theorem conjMap_trace (u : unitary (M n)) (X : M n) :
    Matrix.trace (conjMap u X) = Matrix.trace X := by
  have hu : (u : M n)ᴴ * (u : M n) = 1 := Unitary.coe_star_mul_self u
  rw [conjMap_apply, Matrix.trace_mul_cycle, hu, Matrix.one_mul]

theorem transition_trace [Nonempty k] (U : k → unitary (M n)) (X : M n) :
    Matrix.trace (transition U X) = Matrix.trace X := by
  rw [transition_apply]
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, conjMap_trace, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← two_smul ℝ, smul_smul, ← add_smul]
  have hk : (Fintype.card k : ℝ) ≠ 0 := by positivity
  have h : (1 / 2 : ℝ) + ((4 * (Fintype.card k : ℝ))⁻¹ * ((Fintype.card k : ℝ) * 2)) = 1 := by
    field_simp; norm_num
  rw [h, one_smul]

theorem transition_one [Nonempty k] (U : k → unitary (M n)) : transition U 1 = 1 := by
  have hMap (u : unitary (M n)) : conjMap u 1 = 1 := (basis u).map_one
  rw [transition_apply]
  simp only [hMap, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    ← two_smul ℝ, smul_smul, ← add_smul]
  have hk : (Fintype.card k : ℝ) ≠ 0 := by positivity
  have h : (1 / 2 : ℝ) + ((4 * (Fintype.card k : ℝ))⁻¹ * ((Fintype.card k : ℝ) * 2)) = 1 := by
    field_simp; norm_num
  rw [h, one_smul]

theorem smoothing_pos (U : k → unitary (M n)) (d : ℕ) (X : M n) (hx : X.PosSemidef) :
    ((transition U ^ d) X).PosSemidef := by
  induction d with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hx
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact transition_pos U _ ih

theorem smoothing_trace [Nonempty k] (U : k → unitary (M n)) (d : ℕ) (X : M n) :
    Matrix.trace ((transition U ^ d) X) = Matrix.trace X := by
  induction d with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ d ih => rw [pow_succ', mul_apply_eq_comp, transition_trace, ih]

theorem smoothing_normalized_trace [Nonempty k] (U : k → unitary (M n)) (d : ℕ) (X : M n) :
    normalizedTrace ((transition U ^ d) X) = normalizedTrace X := by
  simp only [normalizedTrace, smoothing_trace]

end Papers.LowTotalDegree.BCSHalting.ALTMatrixSmoothing
