module

public import Papers.LowTotalDegree.GridRankOne
public import Papers.LowTotalDegree.GridResidual
public import Papers.LowTotalDegree.BCSHalting.OperatorJointError
import Mathlib.Tactic

/-! The actual rank-one list for the grid argument has both marginals equal
to the retained state and defect at most twice its table-error mass. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators MatrixOrder ComplexOrder

variable {N H Q A I : Type} [Fintype N] [Fintype H] [Fintype Q] [Fintype A] [Fintype I]

omit [Fintype N] [Fintype H] [Fintype Q] [Fintype A] [Fintype I] in
theorem liftedRankOne_eq_smul {U : Type} (w : ℝ) (u : U → ℂ) :
    liftedRankOne w u = (√w : ℂ) • vecMulVec u (star u) := by
  ext i j
  simp only [liftedRankOne, Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, mul_assoc]

omit [Fintype H] [Fintype Q] [Fintype A] [Fintype I] in
theorem grid_unit_outer_idempotent (u : N → ℂ) (hu : vectorSquare u = 1) :
    let P := vecMulVec u (star u)
    Pᴴ = P ∧ P * P = P ∧ P.trace = 1 := by
  have he : star u ⬝ᵥ u = (vectorSquare u : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, vectorSquare, Complex.ofReal_sum,
      Complex.normSq_eq_conj_mul_self]
  have ht : star u ⬝ᵥ u = 1 := by rw [he, hu, Complex.ofReal_one]
  exact ⟨(Matrix.posSemidef_vecMulVec_self_star u).isHermitian.eq,
    by simp only [Matrix.vecMulVec_mul_vecMulVec, ht, one_smul],
    by rw [Matrix.trace_vecMulVec, dotProduct_comm, ht]⟩

omit [Fintype H] [Fintype Q] [Fintype A] in
theorem grid_rank_one_marginals (u : I → N → ℂ)
    (hu : ∀ i, vectorSquare (u i) = 1) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let W i := liftedRankOne (w i) (u i)
    (∑ i, W i * (W i)ᴴ) = ∑ i, (w i : ℂ) • vecMulVec (u i) (star (u i)) ∧
    (∑ i, (W i)ᴴ * W i) = ∑ i, (w i : ℂ) • vecMulVec (u i) (star (u i)) := by
  let P i := vecMulVec (u i) (star (u i))
  have hP (i : I) := grid_unit_outer_idempotent (u i) (hu i)
  constructor <;> refine sum_congr rfl fun i _ => ?_ <;>
    simp only [liftedRankOne_eq_smul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, (hP i).1]
  all_goals
    change ((√(w i) : ℝ) : ℂ) • P i * (((√(w i) : ℝ) : ℂ) • P i) = (w i : ℂ) • P i
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, (hP i).2.1, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hw i)]

omit [Fintype H] [Fintype Q] [Fintype A] [Fintype I] in
theorem grid_rank_one_isometric_lift (V : Matrix H N ℂ) (w : ℝ) (u : N → ℂ) :
    V * liftedRankOne w u * Vᴴ = liftedRankOne w (V *ᵥ u) := by
  simp only [liftedRankOne_eq_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

omit [Fintype H] [Fintype Q] [Fintype A] [Fintype I] in
/-- Collision trace of a rank-one word, for any Hermitian effect. -/
theorem grid_rank_one_collision_trace (u : N → ℂ) {D : Matrix N N ℂ} (hD : D.IsHermitian) :
    let P := vecMulVec u (star u)
    (P * D * P * D).trace.re = realForm D u u ^ 2 := by
  let P := vecMulVec u (star u)
  let z := star u ⬝ᵥ D *ᵥ u
  have him : z.im = 0 := by
    have hh : star z = z := hD.star_dotProduct_mulVec_comm u u
    rw [Complex.star_def] at hh
    have h := congrArg Complex.im hh
    simp only [Complex.conj_im] at h
    linarith only [h]
  have htr : (D * P).trace = z := by
    simp only [P, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, z]
  have hs : D * P * (D * P) = z • (D * P) := by
    have he : D * P = vecMulVec (D *ᵥ u) (star u) := Matrix.mul_vecMulVec _ _ _
    simp only [he, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, z]
  change (P * D * P * D).trace.re = z.re ^ 2
  rw [Matrix.trace_mul_comm (P * D * P) D,
    show D * (P * D * P) = D * P * (D * P) by simp only [Matrix.mul_assoc],
    hs, Matrix.trace_smul, smul_eq_mul, htr, Complex.mul_re, him, mul_zero, sub_zero, pow_two]

omit [Fintype H] [Fintype I] in
open scoped Classical in
theorem grid_rank_one_defect_le_twice_error
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (u : N → ℂ) (hu : vectorSquare u = 1) (f : Q → A)
    {w : ℝ} (hw : 0 ≤ w) :
    blockDefect p M (liftedRankOne w u) ≤
      2 * w * (∑ x, p x * (1 - realForm (M x (f x)) u u)) := by
  let P := vecMulVec u (star u)
  have hP : Pᴴ = P ∧ P * P = P ∧ P.trace = 1 := grid_unit_outer_idempotent u hu
  rw [liftedRankOne_eq_smul, blockDefect_real_smul, Real.sq_sqrt hw]
  change w * blockDefect p M P ≤ _
  rw [mul_comm (2 : ℝ) w, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  have heq : blockDefect p M P =
      ∑ x, p x * (1 - ∑ a, realForm (M x a) u u ^ 2) := by
    have hcoll (x : Q) (a : A) :
        (P * M x a * P * M x a).trace.re = realForm (M x a) u u ^ 2 :=
      grid_rank_one_collision_trace u ((hM x).1 a).isHermitian
    simp only [blockDefect, hsSquare, hP.1, hP.2.1, hP.2.2, Complex.one_re, hcoll,
      mul_sub, sum_sub_distrib, mul_one, hp₁]
  rw [heq, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have he := single_le_sum (fun a (_ : a ∈ (univ : Finset A)) =>
    sq_nonneg (realForm (M x a) u u)) (mem_univ (f x))
  have h := sq_nonneg (1 - realForm (M x (f x)) u u)
  nlinarith only [mul_le_mul_of_nonneg_left he (hp x), mul_nonneg (hp x) h]

end Papers.LowTotalDegree.Grid
