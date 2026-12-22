module
public import Papers.LowTotalDegree.BCSHalting.ALTClassFrames
import Mathlib.Tactic

/-! Exact class matrix units are the standard coordinate units tensored
with the common-rank identity, transported by the same physical frame. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTClassMatrixUnits

open Matrix Finset ALTClassFrames CenterBlockTwirl
open scoped BigOperators Kronecker

variable {d C : Type} [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C]
variable (n r : C → ℕ)

omit [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem class_entry
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (c : C)
    (X : Matrix (Fin (n c)) (Fin (n c)) ℂ) :
    classes n r V c * amplify (R := Fin (r c)) X * (classes n r V c)ᴴ =
      ∑ i, ∑ j, X i j • units n r V c i j := by
  ext a b
  let F := classes n r V c
  have h (j : Fin (n c)) (v : Fin (r c)) :
      (F * amplify (R := Fin (r c)) X) a (j, v) =
        ∑ i, V c i a v * X i j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    change (∑ u, V c i a u * (X i j * (1 : Matrix (Fin (r c)) (Fin (r c)) ℂ) u v)) = _
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', mem_univ, ite_true]
  change (F * amplify (R := Fin (r c)) X * Fᴴ) a b = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [h, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, units,
    Matrix.mul_apply, smul_eq_mul]
  change (∑ j : Fin (n c), ∑ v : Fin (r c), (∑ i, V c i a v * X i j) *
      star (V c j b v)) = _
  simp_rw [sum_mul]
  let t (i j : Fin (n c)) (v : Fin (r c)) :=
    V c i a v * X i j * star (V c j b v)
  change (∑ j, ∑ v, ∑ i, t i j v) =
    ∑ i, ∑ j, X i j * ∑ v, V c i a v * star (V c j b v)
  calc
    _ = ∑ j, ∑ i, ∑ v, t i j v := sum_congr rfl fun j _ => sum_comm
    _ = ∑ i, ∑ j, ∑ v, t i j v := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      dsimp [t]
      ring

end Papers.LowTotalDegree.BCSHalting.ALTClassMatrixUnits
