module

public import Papers.LowTotalDegree.GridAxisBlocks
public import Papers.LowTotalDegree.Ambient
public import Papers.LowTotalDegree.RevisedTensor.BlockDilationMass
import Mathlib.Tactic

/-! The same-symbol block row replacement used before comparing the two
samplings in the variation bound. Unlike the off-diagonal replacement, here
one sums the equal-symbol blocks before taking their Hilbert–Schmidt norm. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped BigOperators ComplexOrder MatrixOrder

variable {N H T I S : Type*} [Fintype N] [Fintype H] [Fintype T] [Fintype I] [Fintype S]

private theorem block_row_right_bound [DecidableEq H] (F G : S → Matrix H N ℂ)
    (hG : (1 - ∑ a, G a * (G a)ᴴ).PosSemidef) (W : Matrix N N ℂ) :
    rectSquare (∑ a, (F a * W) * (G a)ᴴ) ≤ ∑ a, rectSquare (F a * W) := by
  classical
  have hG' : (1 - ∑ a, ((G a)ᴴ)ᴴ * (G a)ᴴ).PosSemidef := by simpa using hG
  have h := Joint.hs_sum_mul_le hG' (fun a => F a * W)
  simpa only [Joint.hs_eq_trace_re', rectSquare_trace_output] using h

omit [Fintype T] [Fintype I] in
private theorem block_row_left_bound [DecidableEq H] (F G : S → Matrix H N ℂ)
    (hF : (1 - ∑ a, F a * (F a)ᴴ).PosSemidef) (W : Matrix N N ℂ) :
    rectSquare (∑ a, (F a * W) * (G a)ᴴ) ≤ ∑ a, rectSquare (G a * Wᴴ) := by
  have h := block_row_right_bound G F hF Wᴴ
  rw [← rectSquare_adjoint (∑ a, F a * W * (G a)ᴴ)]
  simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h

/-- For an admissible list, replacing both matched-label factors costs at most
twice the error on the state root. The row-cap constraints are on the
dilation space, while the two list marginal caps are on the original space. -/
theorem same_symbol_replacement [DecidableEq H]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (L R : T → S → Matrix H N ℂ)
    (hL : ∀ t, (1 - ∑ a, L t a * (L t a)ᴴ).PosSemidef)
    (hR : ∀ t, (1 - ∑ a, R t a * (R t a)ᴴ).PosSemidef)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hWL : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hWR : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    √(∑ t, p t * ∑ i, rectSquare
      ((∑ a, L t a * W i * (L t a)ᴴ) - (∑ a, R t a * W i * (R t a)ᴴ))) ≤
      2 * √(∑ t, p t * ∑ a, rectSquare ((L t a - R t a) * X)) := by
  let U t i := ∑ a, (L t a - R t a) * W i * (L t a)ᴴ
  let V t i := ∑ a, R t a * W i * (L t a - R t a)ᴴ
  have hUV t i : (∑ a, L t a * W i * (L t a)ᴴ) - (∑ a, R t a * W i * (R t a)ᴴ) =
      U t i + V t i := by
    simp only [U, V, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun a _ => rectangular_conjugation_difference _ _ _ _ _
  have hU t : ∑ i, rectSquare (U t i) ≤ ∑ a, rectSquare ((L t a - R t a) * X) := by
    refine (sum_le_sum fun i _ =>
      block_row_right_bound (fun a => L t a - R t a) (L t) (hL t) (W i)).trans ?_
    rw [Finset.sum_comm]
    exact sum_le_sum fun a _ => state_gram_collapse (L t a - R t a) W hX hWL
  have hV t : ∑ i, rectSquare (V t i) ≤ ∑ a, rectSquare ((L t a - R t a) * X) := by
    refine (sum_le_sum fun i _ =>
      block_row_left_bound (R t) (fun a => L t a - R t a) (hR t) (W i)).trans ?_
    rw [Finset.sum_comm]
    exact sum_le_sum fun a _ => state_gram_collapse (L t a - R t a) (fun i => (W i)ᴴ) hX
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hWR)
  simp only [hUV]
  refine (rectSquare_weighted_triangle p hp U V).trans ?_
  rw [two_mul]
  exact add_le_add
    (Real.sqrt_le_sqrt (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hU t) (hp t)))
    (Real.sqrt_le_sqrt (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hV t) (hp t)))


omit [Fintype T] [Fintype I] in
/-- The dilated projectors times the isometry satisfy the row cap. -/
theorem projected_row_cap [DecidableEq N] [DecidableEq H]
    (V : Matrix H N ℂ) (hV : Vᴴ * V = 1)
    (E : S → Matrix H H ℂ) (hE : ∀ a, (E a).IsHermitian) (hP : ∀ a, E a * E a = E a)
    (hSum : ∑ a, E a = 1) :
    (1 - ∑ a, (E a * V) * (E a * V)ᴴ).PosSemidef := by
  have hVV : (1 - V * Vᴴ).PosSemidef := Joint.contr_adj (by rw [hV, sub_self]; exact .zero)
  have h := Matrix.posSemidef_sum (R := ℂ) univ fun a _ => hVV.mul_mul_conjTranspose_same (E a)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, (hE _).eq,
    hP,
    Finset.sum_sub_distrib, hSum] at h
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc, (hE _).eq] using h

omit [Fintype T] [Fintype I] in
/-- The original point effects times the isometry also satisfy the row cap.
The only point-effect input required is the standard summed effect-square bound. -/
theorem point_effect_row_cap [DecidableEq N] [DecidableEq H]
    (V : Matrix H N ℂ) (hV : Vᴴ * V = 1)
    (M : S → Matrix N N ℂ) (hM : ∀ a, (M a).IsHermitian)
    (hSum : (1 - ∑ a, M a * M a).PosSemidef) :
    (1 - ∑ a, (V * M a) * (V * M a)ᴴ).PosSemidef := by
  have hVV : (1 - V * Vᴴ).PosSemidef := Joint.contr_adj (by rw [hV, sub_self]; exact .zero)
  have h := hVV.add (hSum.mul_mul_conjTranspose_same V)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, (hM _).eq] at h ⊢
  convert h using 1
  abel


omit [Fintype N] [Fintype T] [Fintype I] [Fintype H] [Fintype S] in
theorem symbolProjector_hermitian (label : H → S) (a : S) :
    (symbolProjector label a).IsHermitian := by
  classical
  change (symbolProjector label a)ᴴ = symbolProjector label a
  simp only [symbolProjector, diagonal_conjTranspose]
  congr
  funext i
  by_cases h : label i = a <;> simp [h]

omit [Fintype N] [Fintype T] [Fintype I] [Fintype S] in
theorem symbolProjector_idempotent (label : H → S) (a : S) :
    (symbolProjector label a) * (symbolProjector label a) = symbolProjector label a := by
  classical
  simp only [symbolProjector, diagonal_mul_diagonal]
  congr
  funext i
  by_cases h : label i = a <;> simp [h]

omit [Fintype N] [Fintype T] [Fintype I] [Fintype H] in
theorem symbolProjector_complete [DecidableEq H] (label : H → S) :
    ∑ a, symbolProjector label a = 1 := by
  classical
  ext i j
  simp only [symbolProjector, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

omit [Fintype T] [Fintype I] in
/-- The manuscript's residual `v_x` on the undilated space. -/
noncomputable def pointResidual (M : S → Matrix N N ℂ) (W : Matrix N N ℂ) :
    Matrix N N ℂ := W - ∑ a, M a * W * M a

/-- The one-point residual replacement, stated for the actual disagreement
mask in a dilation with one label per basis block. -/
theorem residual_mask_replacement [DecidableEq N]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (V : T → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (label : T → H → S)
    (M : T → S → Matrix N N ℂ) (hM : ∀ t a, (M t a).IsHermitian)
    (hSq : ∀ t, (1 - ∑ a, M t a * M t a).PosSemidef)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hWL : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hWR : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    √(∑ t, p t * ∑ i, rectSquare
      (V t * pointResidual (M t) (W i) * (V t)ᴴ -
        disagreeMask (label t) (V t * W i * (V t)ᴴ))) ≤
      2 * √(∑ t, p t * ∑ a,
        rectSquare (localDilationError (V t) (symbolProjector (label t) a) (M t a) * X)) := by
  classical
  let P t a := symbolProjector (label t) a * V t
  let Q t a := V t * M t a
  have hP t := projected_row_cap (V t) (hV t) (symbolProjector (label t))
    (symbolProjector_hermitian (label t)) (symbolProjector_idempotent (label t))
    (symbolProjector_complete (label t))
  have hQ t := point_effect_row_cap (V t) (hV t) (M t) (hM t) (hSq t)
  have h := same_symbol_replacement p hp P Q hP hQ W hX hWL hWR
  have he t i : V t * pointResidual (M t) (W i) * (V t)ᴴ -
      disagreeMask (label t) (V t * W i * (V t)ᴴ) =
      (∑ a, P t a * W i * (P t a)ᴴ) - (∑ a, Q t a * W i * (Q t a)ᴴ) := by
    simp only [P, Q, pointResidual, disagreeMask_eq_remove_diagonal,
      Matrix.conjTranspose_mul, (symbolProjector_hermitian _ _).eq, (hM _ _).eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    abel
  simp only [he]
  exact h

end Papers.LowTotalDegree.Grid
