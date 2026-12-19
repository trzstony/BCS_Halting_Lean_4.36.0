module

public import Papers.LowTotalDegree.BCSHalting.ALTMatrixSmoothing
import Mathlib.Tactic

/-! Uniform Frobenius and multiplier bounds for every coordinate
smoothing power, including depths varying with the coordinate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTSmoothingBounds

open Matrix ALTHermitianCoarea ALTMaximalBadFamily ALTMatrixSmoothing ALTMatrixCoarea
open ALTNormalizedCoarea SlofstraSixRows
open scoped Matrix.Norms.Frobenius

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [Nonempty k]

theorem transition_linear_bound {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : k → unitary (M n)) (F : M n →ₗ[ℂ] H) (X : M n) (C : ℝ) (h0 : ‖F X‖ ≤ C)
    (h1 : ∀ g, ‖F (conjMap (U g) X)‖ ≤ C) (h2 : ∀ g, ‖F (conjMap (star (U g)) X)‖ ≤ C) :
    ‖F (transition U X)‖ ≤ C := by
  let h : ℝ := Fintype.card k
  have hh : 0 < h := by dsimp [h]; positivity
  have hS : ‖∑ g, (F (conjMap (U g) X) + F (conjMap (star (U g)) X))‖ ≤ h * (C + C) :=
    (norm_sum_le _ _).trans (by
      have ht := Finset.sum_le_sum (s := Finset.univ) (fun g (_ : g ∈ Finset.univ) =>
        (norm_add_le _ _).trans (add_le_add (h1 g) (h2 g)))
      simpa only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using ht)
  change ‖(F.restrictScalars ℝ) (transition U X)‖ ≤ C
  rw [transition_apply]
  simp only [map_add, map_smul, map_sum]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (4 * (Fintype.card k : ℝ))⁻¹)]
  calc
    _ ≤ (1 / 2 : ℝ) * C + (4 * h)⁻¹ * (h * (C + C)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num : 0 ≤ (1 / 2 : ℝ)))
        (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ (4 * h)⁻¹))
    _ = _ := by field_simp; ring

theorem transition_norm_le (U : k → unitary (M n)) (X : M n) :
    ‖transition U X‖ ≤ ‖X‖ :=
  transition_linear_bound U LinearMap.id X ‖X‖ le_rfl
    (fun g => (basis_norm (U g) X).le) (fun g => (basis_norm (star (U g)) X).le)

theorem power_norm_le (U : k → unitary (M n)) (d : ℕ) (X : M n) :
    ‖(transition U ^ d) X‖ ≤ ‖X‖ := by
  induction d with
  | zero => simp only [pow_zero, one_apply_eq_self, le_refl]
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (transition_norm_le U _).trans ih

def Lmul (A : M n) : M n →ₗ[ℂ] M n where
  toFun X := A * X
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

def Rmul (A : M n) : M n →ₗ[ℂ] M n where
  toFun X := X * A
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

theorem left_bound_conj (u : unitary (M n)) (X : M n) (K : ℝ)
    (hX : ∀ A, ‖X * A‖ ≤ K * ‖A‖) (A : M n) :
    ‖conjMap u X * A‖ ≤ K * ‖A‖ := by
  rw [conjMap_apply, Matrix.mul_assoc, Matrix.mul_assoc, frobenius_unitary_mul]
  have h := hX ((u : M n)ᴴ * A)
  change ‖X * ((↑(star u) : M n) * A)‖ ≤ K * ‖(↑(star u) : M n) * A‖ at h
  rwa [frobenius_unitary_mul] at h

theorem right_bound_conj (u : unitary (M n)) (X : M n) (K : ℝ)
    (hX : ∀ A, ‖A * X‖ ≤ K * ‖A‖) (A : M n) :
    ‖A * conjMap u X‖ ≤ K * ‖A‖ := by
  rw [conjMap_apply, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A]
  change ‖(A * (u : M n) * X) * (↑(star u) : M n)‖ ≤ _
  rw [frobenius_mul_unitary]
  have h := hX (A * (u : M n))
  rwa [frobenius_mul_unitary] at h

theorem transition_multiplier_bound (U : k → unitary (M n)) (X : M n) (K : ℝ)
    (hX : ∀ A, ‖X * A‖ ≤ K * ‖A‖ ∧ ‖A * X‖ ≤ K * ‖A‖) (A : M n) :
    ‖transition U X * A‖ ≤ K * ‖A‖ ∧ ‖A * transition U X‖ ≤ K * ‖A‖ :=
  ⟨transition_linear_bound U (Rmul A) X _ (hX A).1
    (fun g => left_bound_conj (U g) X K (fun B => (hX B).1) A)
    (fun g => left_bound_conj (star (U g)) X K (fun B => (hX B).1) A),
   transition_linear_bound U (Lmul A) X _ (hX A).2
    (fun g => right_bound_conj (U g) X K (fun B => (hX B).2) A)
    (fun g => right_bound_conj (star (U g)) X K (fun B => (hX B).2) A)⟩

theorem power_multiplier_bound (U : k → unitary (M n)) (d : ℕ) (X : M n) (K : ℝ)
    (hX : ∀ A, ‖X * A‖ ≤ K * ‖A‖ ∧ ‖A * X‖ ≤ K * ‖A‖) :
    ∀ A, ‖((transition U ^ d) X) * A‖ ≤ K * ‖A‖ ∧ ‖A * ((transition U ^ d) X)‖ ≤ K * ‖A‖ := by
  induction d with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hX
  | succ d ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    exact transition_multiplier_bound U _ K ih

end Papers.LowTotalDegree.BCSHalting.ALTSmoothingBounds
