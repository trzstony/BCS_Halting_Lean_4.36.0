module

public import Papers.LowTotalDegree.BCSHalting.CVYFullMatrixWalkEnergy
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! Finite uniform matrix averages transport through rectangular ticket
decomposition and fixed left/right actions. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullMatrixMean

open Matrix Finset CVYFullMatrixPoincare CVYFullMatrixWalkAverages CVYFullMatrixWalkEnergy

variable {n I J : Type} [Fintype n] [Fintype I] [Fintype J]
local notation "M" => Matrix n n ℂ

theorem mean_mul_left (A : M) (X : I → M) :
    mean (fun i => A * X i) = A * mean X := by
  rw [mean_eq_sum, mean_eq_sum, Matrix.mul_smul, Matrix.mul_sum]

theorem mean_mul_right (X : I → M) (A : M) :
    mean (fun i => X i * A) = mean X * A := by
  rw [mean_eq_sum, mean_eq_sum, Matrix.smul_mul, Matrix.sum_mul]

omit [Fintype n] in
theorem mean_equiv (e : I ≃ J) (X : J → M) : mean (fun i => X (e i)) = mean X := by
  rw [mean_eq_sum, mean_eq_sum, Fintype.card_congr e, Equiv.sum_comp e X]

omit [Fintype n] in
theorem mean_prod (X : I × J → M) :
    mean X = mean (fun i => mean (fun j => X (i, j))) := by
  simp only [mean_eq_sum, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, mul_inv,
    ← Finset.smul_sum, smul_smul]

omit [Fintype n] in
theorem mean_const [Nonempty I] (X : M) : mean (fun _ : I => X) = X := by
  rw [mean_eq_sum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

omit [Fintype n] in
theorem mean_bool (X Y : M) : mean (fun b : Bool => if b then X else Y) = mid X Y := by
  rw [mean_eq_sum]
  simp only [Fintype.card_bool, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, mid]
  norm_num only [Nat.cast_ofNat, one_div]

omit [Fintype n] in
theorem mean_fin_four (X Y Z : M) :
    mean (fun b : Fin 4 => if b.val < 2 then X else if b.val = 2 then Y else Z) =
      (1 / 2 : ℝ) • X + (1 / 4 : ℝ) • Y + (1 / 4 : ℝ) • Z := by
  rw [mean_eq_sum]
  norm_num [Fin.sum_univ_succ]
  module

omit [Fintype n] in
theorem mean_prod_fun (X : I → J → M) :
    mean (fun p : I × J => X p.1 p.2) = mean (fun i => mean (X i)) := mean_prod _

end Papers.LowTotalDegree.BCSHalting.CVYFullMatrixMean
