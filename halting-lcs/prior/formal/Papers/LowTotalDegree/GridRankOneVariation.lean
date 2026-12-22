module

public import Papers.LowTotalDegree.GridFineSlotLaw
public import Papers.LowTotalDegree.GridLiftVariation
import Mathlib.Tactic

/-! Apply the real grid variation bound to the optimizer's precise rank-one
list, with the original two separate slot-label maps. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators ComplexOrder MatrixOrder

variable {N H Q A I : Type} [Fintype N] [Fintype H] [Fintype Q] [Fintype A] [Fintype I]

open scoped Classical in
theorem grid_rank_one_exclusive_bound
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (V : Q × Q → Matrix H N ℂ) (f g : Q × Q → H → A)
    {X : Matrix N N ℂ} (u : I → N → ℂ) (hu : ∀ i, vectorSquare (u i) = 1)
    (table : I → Q → A) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : (X * X - ∑ i, (w i : ℂ) • vecMulVec (u i) (star (u i))).PosSemidef)
    {m α ε : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α) (hε : 0 ≤ ε) (hsmall : 64 * m * α ≤ 1)
    (hvar : ∀ {L : Type} [Fintype L] (W : L → Matrix N N ℂ),
      (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef →
      (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef →
      meanHS (fun t i =>
        disagreeMask (f t) (V t * W i * (V t)ᴴ) -
        disagreeMask (g t) (V t * W i * (V t)ᴴ)) ≤
        √(2 * m * α * (∑ i, blockDefect p M (W i))) + 20 * √ε) :
    let s := ∑ i, w i * ∑ x, p x * (1 - realForm (M x (table i x)) (u i) (u i))
    let L := 𝔼 t : Q × Q, ∑ i, w i * ∑ j, ∑ k, if (f t j = f t k) ≠ (g t j = g t k) then
      Complex.normSq ((V t *ᵥ u i) j) * Complex.normSq ((V t *ᵥ u i) k) else 0
    L ≤ s / 16 + 10 * √(s * ε) + 400 * ε := by
  let W i := liftedRankOne (w i) (u i)
  let s := ∑ i, w i * ∑ x, p x * (1 - realForm (M x (table i x)) (u i) (u i))
  let L := 𝔼 t : Q × Q, ∑ i, w i * ∑ j, ∑ k, if (f t j = f t k) ≠ (g t j = g t k) then
    Complex.normSq ((V t *ᵥ u i) j) * Complex.normSq ((V t *ᵥ u i) k) else 0
  have hMargs := grid_rank_one_marginals u hu w hw
  have hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef := by rw [hMargs.1]; exact hW
  have hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef := by rw [hMargs.2]; exact hW
  have hnorm := hvar W hl hr
  have he (t : Q × Q) (i : I) := grid_fine_exclusive_probability (hw i) (V t) (u i) (f t) (g t)
  have he' (t : Q × Q) (i : I) :
      rectSquare (disagreeMask (f t) (V t * W i * (V t)ᴴ) -
        disagreeMask (g t) (V t * W i * (V t)ᴴ)) =
      w i * ∑ j, ∑ k, if (f t j = f t k) ≠ (g t j = g t k) then
        Complex.normSq ((V t *ᵥ u i) j) * Complex.normSq ((V t *ᵥ u i) k) else 0 := by
    rw [he, sum_comm]
  simp only [meanHS, he'] at hnorm
  change √L ≤ _ at hnorm
  have hd : (∑ i, blockDefect p M (W i)) ≤ 2 * s := by
    unfold s
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact grid_rank_one_defect_le_twice_error p hp hp₁ M hM (u i) (hu i) (table i) (hw i)
  have hroot := hnorm.trans (add_le_add
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * m * α))) le_rfl)
  have hre : 2 * m * α * (2 * s) = 4 * m * α * s := by ring
  rw [hre] at hroot
  have hs : 0 ≤ s := sum_nonneg fun i _ => mul_nonneg (hw i) (sum_nonneg fun x _ =>
    mul_nonneg (hp x) (sub_nonneg.mpr ((unit_povm_distribution (M x) (hM x) (u i) (hu i)).1 _).2))
  have hL : 0 ≤ L := expect_nonneg fun t _ => sum_nonneg fun i _ => mul_nonneg (hw i)
    (sum_nonneg fun j _ => sum_nonneg fun k _ =>
      ite_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) le_rfl)
  exact rank_one_exclusive_error hs hε hsmall (by
    have hb := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hroot
    rwa [Real.sq_sqrt hL] at hb)

end Papers.LowTotalDegree.Grid
