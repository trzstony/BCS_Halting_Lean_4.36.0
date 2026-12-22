module

public import Papers.LowTotalDegree.GridVariation
public import Papers.LowTotalDegree.StrategyDistance
import Mathlib.Tactic

/-! The pair-experiment error budget by inserting Bob's point effect. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Comparison RevisedTensor StrategyMatrix
open scoped ComplexOrder MatrixOrder BigOperators

variable {H N A T : Type} [Fintype H] [Fintype N] [Fintype A] [Fintype T]

omit [Fintype H] [Fintype T] in
private theorem povm_sum_sq_cap [DecidableEq N] {M : A → Matrix N N ℂ}
    (hM : IsPOVM M) : (1 - ∑ a, M a * M a).PosSemidef := by
  classical
  rw [← hM.2, ← sum_sub_distrib]
  refine Matrix.posSemidef_sum univ fun a _ => ?_
  have hsum : (∑ b ∈ univ.erase a, M b) + M a = 1 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ a)).trans hM.2
  have hR : (1 - M a).PosSemidef := by
    rw [← hsum, add_sub_cancel_right]
    exact posSemidef_sum _ fun b _ => hM.1 b
  let K := CFC.sqrt (M a)
  have hK : Kᴴ = K := Merge.sqrt_herm (M a)
  have hK₂ : K * K = M a := Merge.sqrt_sq (hM.1 a)
  have h := hR.conjTranspose_mul_mul_same K
  rw [hK, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hK₂, ← hK₂,
    show K * (K * K) * K = (K * K) * (K * K) by simp only [Matrix.mul_assoc]] at h
  simpa only [hK₂] using h

omit [Fintype A] [Fintype T] in
private theorem rect_sub_exact (U W : Matrix H N ℂ) :
    rectSquare (U - W) = rectSquare U + rectSquare W - 2 * (Uᴴ * W).trace.re := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (Uᴴ * W))
  have he : (Wᴴ * U).trace.re = (Uᴴ * W).trace.re := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_re] using h
  simp only [rectSquare, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re, he]
  ring

omit [Fintype T] in
/-- A vector disagreement norm is at most twice the loss of any two POVMs.
The right effect is already transposed, as in the manuscript convention. -/
theorem effect_difference_sq_le_loss [DecidableEq H] [DecidableEq N]
    (Z : Matrix H N ℂ) {L : A → Matrix H H ℂ} {R : A → Matrix N N ℂ}
    (hL : IsPOVM L) (hR : IsPOVM R) :
    (∑ a, rectSquare (L a * Z - Z * R a)) ≤ 2 * rectLoss Z L R := by
  have hLl (a : A) : (L a)ᴴ * L a = L a * L a := by rw [(hL.1 a).isHermitian.eq]
  have hRr (a : A) : (R a)ᴴ * R a = R a * R a := by rw [(hR.1 a).isHermitian.eq]
  have hnormL : (∑ a, rectSquare (L a * Z)) ≤ rectSquare Z := by
    rw [left_gram_collapse Z L]
    have h := Complex.nonneg_iff.mp
      ((povm_sum_sq_cap hL).conjTranspose_mul_mul_same Z).trace_nonneg
    simp only [hLl, rectSquare]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub,
      Complex.sub_re] at h
    exact sub_nonneg.mp h.1
  have hnormR : (∑ a, rectSquare (Z * R a)) ≤ rectSquare Z := by
    conv_lhs =>
      enter [2, a]
      rw [← (hR.1 a).isHermitian.eq]
    rw [right_gram_collapse Z R]
    have h := Complex.nonneg_iff.mp ((povm_sum_sq_cap hR).mul_mul_conjTranspose_same Z).trace_nonneg
    simp only [hRr, rectSquare_trace_output]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub,
      Complex.sub_re] at h
    exact sub_nonneg.mp h.1
  have hcross (a : A) : (((L a * Z)ᴴ) * (Z * R a)).trace.re =
      (L a * Z * R a * Zᴴ).trace.re := by
    rw [Matrix.conjTranspose_mul, (hL.1 a).isHermitian.eq, Matrix.mul_assoc, trace_mul_comm Zᴴ]
    simp only [Matrix.mul_assoc]
  simp only [rect_sub_exact, hcross, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, rectLoss]
  dsimp only [rectSquare] at hnormL hnormR ⊢
  linarith

omit [Fintype A] [Fintype T] in
theorem left_lift_rectSquare [DecidableEq N]
    (V : Matrix H N ℂ) (hV : Vᴴ * V = 1) (Y : Matrix N N ℂ) :
    rectSquare (V * Y) = rectSquare Y := by
  simp only [rectSquare, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V Y, hV, Matrix.one_mul]

omit [Fintype T] in
/-- With Bob inserted between the two terms, the error for each sampled pair
slot is controlled by its joint loss and by the loss of the axis-averaged POVM
at that point. The original ordered pair, and even repeated points, are
allowed in the indexing type. -/
theorem pair_effect_replacement [DecidableEq H] [DecidableEq N]
    (V : Matrix H N ℂ) (hV : Vᴴ * V = 1)
    (E : A → Matrix H H ℂ) (hE : IsPOVM E)
    (M R : A → Matrix N N ℂ) (hM : IsPOVM M) (hR : IsPOVM R)
    (X : Matrix N N ℂ) :
    (∑ a, rectSquare (E a * (V * X) - (V * X) * R a)) ≤
        2 * rectLoss (V * X) E R ∧
    (∑ a, rectSquare ((V * X) * R a - V * M a * X)) ≤ 2 * rectLoss X M R := by
  refine ⟨effect_difference_sq_le_loss _ hE hR, ?_⟩
  have he (a : A) : rectSquare ((V * X) * R a - V * M a * X) =
      rectSquare (M a * X - X * R a) := by
    rw [show V * X * R a - V * M a * X = V * (X * R a - M a * X) by
      simp only [Matrix.mul_sub, Matrix.mul_assoc]]
    rw [left_lift_rectSquare V hV, ← rectSquare_neg, neg_sub]
  simp only [he]
  exact effect_difference_sq_le_loss _ hM hR


/-- Average both parts of the Bob insertion over the same sampler, and take
the Hilbert–Schmidt triangle inequality before replacing either loss. -/
theorem pair_effect_replacement_averaged [DecidableEq H] [DecidableEq N]
    (V : T → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (E : T → A → Matrix H H ℂ) (hE : ∀ t, IsPOVM (E t))
    (M R : T → A → Matrix N N ℂ) (hM : ∀ t, IsPOVM (M t)) (hR : ∀ t, IsPOVM (R t))
    (X : Matrix N N ℂ) :
    meanHS (fun t a => localDilationError (V t) (E t a) (M t a) * X) ≤
      √(2 * 𝔼 t, rectLoss (V t * X) (E t) (R t)) +
        √(2 * 𝔼 t, rectLoss X (M t) (R t)) := by
  let L (t : T) (a : A) := E t a * (V t * X) - (V t * X) * R t a
  let R' (t : T) (a : A) := (V t * X) * R t a - V t * M t a * X
  have hsplit (t : T) (a : A) :
      localDilationError (V t) (E t a) (M t a) * X = L t a + R' t a := by
    simp only [L, R', localDilationError, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hh t := pair_effect_replacement (V t) (hV t) (E t) (hE t) (M t) (R t) (hM t) (hR t) X
  simp only [hsplit]
  refine (meanHS_add L R').trans (add_le_add ?_ ?_)
  · unfold meanHS
    apply Real.sqrt_le_sqrt
    rw [mul_expect]
    exact expect_le_expect fun t _ => (hh t).1
  · unfold meanHS
    apply Real.sqrt_le_sqrt
    rw [mul_expect]
    exact expect_le_expect fun t _ => (hh t).2

omit [Fintype H] in
/-- The manuscript's defect bound e ≤ 2 δ_a, obtained after averaging the
Schmidt-basis Gram lemma with the point weights. -/
theorem defect_le_twice_axis_error [DecidableEq N] (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (hpsum : ∑ t, p t = 1)
    (M R : T → A → Matrix N N ℂ) (hM : ∀ t, IsPOVM (M t)) (hR : ∀ t, IsPOVM (R t))
    {X : Matrix N N ℂ} (hX : X.PosSemidef) :
    blockDefect p M X ≤ 2 * ∑ t, p t * rectLoss X (M t) (R t) := by
  have he : blockDefect p M X = ∑ t, p t * dsq X (M t) (M t) := by
    simp only [blockDefect, hsSquare, hX.isHermitian.eq, dsq, mul_sub,
      sum_sub_distrib, ← Finset.sum_mul, hpsum, one_mul]
    congr 1
    exact sum_congr rfl fun t _ => by
      congr 1
      exact sum_congr rfl fun a _ => by
        rw [show X * M t a * X * M t a = X * (M t a * X * M t a) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  rw [he, Finset.mul_sum]
  simp only [rectLoss_of_hermitian hX.isHermitian, mul_left_comm (2 : ℝ)]
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (gram_lemma_self hX (hM t) (hR t)) (hp t)

end Papers.LowTotalDegree.Grid
