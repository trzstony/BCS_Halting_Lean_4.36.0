module

public import Papers.LowTotalDegree.StrategyMatrix
import Mathlib.Tactic

/-! Opposite-side disagreement on the original, possibly rectangular tensor product. -/

@[expose] public section

namespace Papers.LowTotalDegree.StrategyMatrix

open Matrix Finset Comparison
open Papers.LowTotalDegree.Dilation
open scoped MatrixOrder ComplexOrder

variable {ι κ C : Type} [Fintype ι] [Fintype κ] [Fintype C]

/-- Disagreement on a rectangular bipartite vector. The right effect uses the matrix
convention, so it is the transpose of the physical effect. -/
noncomputable def rectLoss (Z : Matrix ι κ ℂ) (M : C → Matrix ι ι ℂ)
    (N : C → Matrix κ κ ℂ) : ℝ :=
  (Zᴴ * Z).trace.re - ∑ a, (M a * Z * N a * Zᴴ).trace.re

private noncomputable def rectLeft (Z : Matrix ι κ ℂ) (M : C → Matrix ι ι ℂ) :
    PiLp 2 (fun _ : C => EuclideanSpace ℂ (ι × κ)) :=
  WithLp.toLp 2 fun a => hs (M a * Z)

private noncomputable def rectRight (Z : Matrix ι κ ℂ) (N : C → Matrix κ κ ℂ) :
    PiLp 2 (fun _ : C => EuclideanSpace ℂ (ι × κ)) :=
  WithLp.toLp 2 fun a => hs (Z * N a)

private lemma hs_inner (Z W : Matrix ι κ ℂ) : inner ℂ (hs Z) (hs W) = (Zᴴ * W).trace := by
  rw [trace_conjTranspose_mul_eq_dot]
  simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma rect_inner (Z : Matrix ι κ ℂ) {M : C → Matrix ι ι ℂ} (hM : ∀ a, (M a).IsHermitian)
    (N : C → Matrix κ κ ℂ) :
    (inner ℂ (rectLeft Z M) (rectRight Z N)).re =
      ∑ a, (M a * Z * N a * Zᴴ).trace.re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (inner ℂ (hs (M a * Z)) (hs (Z * N a))).re = _
  rw [hs_inner, conjTranspose_mul, (hM a).eq, Matrix.mul_assoc, trace_mul_comm Zᴴ]
  simp only [Matrix.mul_assoc]

lemma rectLoss_of_hermitian {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian)
    (M N : C → Matrix ι ι ℂ) : rectLoss Z M N = dsq Z M N := by
  simp [rectLoss, dsq, hZ.eq]

variable [DecidableEq ι] [DecidableEq κ]

private lemma pow_sub_psd {M : C → Matrix ι ι ℂ} (hM : IsPOVM M) (a : C) :
    (M a - M a * M a).PosSemidef := by
  classical
  have hsum : (∑ b ∈ univ.erase a, M b) + M a = 1 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ a)).trans hM.2
  have hR : (1 - M a).PosSemidef := by
    rw [← hsum, add_sub_cancel_right]
    exact posSemidef_sum _ fun b _ => hM.1 b
  let S := CFC.sqrt (M a)
  have hS : Sᴴ = S := Merge.sqrt_herm (M a)
  have hS₂ : S * S = M a := Merge.sqrt_sq (hM.1 a)
  have h := hR.conjTranspose_mul_mul_same S
  rw [hS, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hS₂, ← hS₂,
    show S * (S * S) * S = (S * S) * (S * S) by simp only [Matrix.mul_assoc]] at h
  simpa only [hS₂] using h

omit [DecidableEq κ] in
private lemma rect_left_norm (Z : Matrix ι κ ℂ) {M : C → Matrix ι ι ℂ} (hM : IsPOVM M) :
    ‖rectLeft Z M‖ ^ 2 ≤ (Zᴴ * Z).trace.re := by
  have hP : (1 - ∑ a, M a * M a).PosSemidef := by
    rw [← hM.2, ← Finset.sum_sub_distrib]
    exact posSemidef_sum _ fun a _ => pow_sub_psd hM a
  have h := (Complex.nonneg_iff.mp (hP.conjTranspose_mul_mul_same Z).trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub, Complex.sub_re,
    Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum] at h
  rw [PiLp.norm_sq_eq_of_L2]
  refine (le_of_eq ?_).trans (sub_nonneg.mp h)
  apply Finset.sum_congr rfl
  intro a _
  change ‖hs (M a * Z)‖ ^ 2 = _
  rw [hs_norm_sq, conjTranspose_mul, (hM.1 a).isHermitian.eq]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
private lemma rect_right_norm (Z : Matrix ι κ ℂ) {N : C → Matrix κ κ ℂ} (hN : IsPOVM N) :
    ‖rectRight Z N‖ ^ 2 ≤ (Zᴴ * Z).trace.re := by
  have h := rect_left_norm Zᴴ hN
  rw [conjTranspose_conjTranspose, trace_mul_comm Z, PiLp.norm_sq_eq_of_L2] at h
  rw [PiLp.norm_sq_eq_of_L2]
  refine (le_of_eq ?_).trans h
  apply Finset.sum_congr rfl
  intro a _
  change ‖hs (Z * N a)‖ ^ 2 = ‖hs (N a * Zᴴ)‖ ^ 2
  rw [hs_norm_sq, hs_norm_sq, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, (hN.1 a).isHermitian.eq, trace_mul_comm]

private noncomputable def leftExt (Z : Matrix ι κ ℂ) (M : C → Matrix ι ι ℂ) :=
  ext3 (rectLeft Z M) (Pi.single 0 (↑(√((Zᴴ * Z).trace.re - ‖rectLeft Z M‖ ^ 2)) : ℂ))

private noncomputable def rightExt (Z : Matrix ι κ ℂ) (N : C → Matrix κ κ ℂ) :=
  ext3 (rectRight Z N) (Pi.single 1 (↑(√((Zᴴ * Z).trace.re - ‖rectRight Z N‖ ^ 2)) : ℂ))

private lemma rect_ext_sq (Z : Matrix ι κ ℂ) {M : C → Matrix ι ι ℂ} {N : C → Matrix κ κ ℂ}
    (hM : IsPOVM M) (hN : IsPOVM N) :
    ‖leftExt Z M - rightExt Z N‖ ^ 2 = 2 * rectLoss Z M N := by
  have he := ext_dist_sq (𝕜 := ℂ) (rect_left_norm Z hM) (rect_right_norm Z hN)
    (by decide : (0 : Fin 3) ≠ 1)
  change ‖leftExt Z M - rightExt Z N‖ ^ 2 =
    2 * (_ - (inner ℂ (rectLeft Z M) (rectRight Z N)).re) at he
  rw [rect_inner Z (fun a => (hM.1 a).isHermitian) N, ← rectLoss] at he
  exact he

/-- The rectangular disagreement is nonnegative. -/
theorem rectLoss_nonneg (Z : Matrix ι κ ℂ) {M : C → Matrix ι ι ℂ} {N : C → Matrix κ κ ℂ}
    (hM : IsPOVM M) (hN : IsPOVM N) : 0 ≤ rectLoss Z M N := by
  linarith [sq_nonneg ‖leftExt Z M - rightExt Z N‖, rect_ext_sq Z hM hN]

/-- The three-edge opposite-side chain, with each disagreement written left-first. No
projectivity or rank assumptions, and no padding of the original local spaces. -/
theorem rect_chain3 (Z : Matrix ι κ ℂ) {M P : C → Matrix ι ι ℂ} {N Q : C → Matrix κ κ ℂ}
    (hM : IsPOVM M) (hN : IsPOVM N) (hP : IsPOVM P) (hQ : IsPOVM Q) :
    rectLoss Z M Q ≤ 3 * (rectLoss Z M N + rectLoss Z P N + rectLoss Z P Q) := by
  let a := ‖leftExt Z M - rightExt Z N‖
  let b := ‖leftExt Z P - rightExt Z N‖
  let c := ‖leftExt Z P - rightExt Z Q‖
  have h := norm_sub_le_norm_sub_add_norm_sub (leftExt Z M) (rightExt Z N) (rightExt Z Q)
  have h' := norm_sub_le_norm_sub_add_norm_sub (rightExt Z N) (leftExt Z P) (rightExt Z Q)
  rw [norm_sub_rev (rightExt Z N) (leftExt Z P)] at h'
  have htotal : ‖leftExt Z M - rightExt Z Q‖ ≤ a + b + c := by
    change ‖leftExt Z M - rightExt Z Q‖ ≤ a + ‖rightExt Z N - rightExt Z Q‖ at h
    change ‖rightExt Z N - rightExt Z Q‖ ≤ b + c at h'
    linarith
  have hSq := pow_le_pow_left₀ (norm_nonneg _) htotal 2
  have hbound : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have hfinal := hSq.trans hbound
  dsimp only [a, b, c] at hfinal
  rw [rect_ext_sq Z hM hQ, rect_ext_sq Z hM hN, rect_ext_sq Z hP hN, rect_ext_sq Z hP hQ] at hfinal
  linarith

open Cslib.Quantum

/-- The rectangular disagreement is exactly the outcome-disagreement event in cslib. -/
theorem rectLoss_eq_pr (ψ : EuclideanSpace ℂ (ι × κ)) (M : POVM C ι) (N : POVM C κ) :
    rectLoss (coeff ψ) M.effect (transposePOVM N).effect =
      EndToEnd.pr ψ M N (fun a b => a ≠ b) := by
  classical
  have hn : (((coeff ψ)ᴴ * coeff ψ).trace).re = ‖ψ‖ ^ 2 := by
    rw [← hs_norm_sq, hs_coeff]
  let p (a b : C) := (M.kronecker N).prob ψ (a,b)
  have hsum : ∑ a, ∑ b, p a b = ‖ψ‖ ^ 2 := by
    rw [← Fintype.sum_prod_type']
    exact (M.kronecker N).sum_prob ψ
  have hdiag (a : C) :
      ((M.effect a * coeff ψ * (transposePOVM N).effect a * (coeff ψ)ᴴ).trace).re = p a a := by
    dsimp only [p]
    rw [prob_trace, trace_mul_comm (coeff ψ)ᴴ]
    rfl
  unfold rectLoss EndToEnd.pr
  rw [hn, ← hsum]
  simp only [hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∑ b, (if a = b then p a b else 0) = p a a := by simp
  rw [← h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by
    by_cases h : a = b <;> simp [h, p]

/-- Writing the right measurement in physical convention is involutive. -/
theorem rectLoss_eq_pr_transposed (ψ : EuclideanSpace ℂ (ι × κ))
    (M : POVM C ι) (N : POVM C κ) :
    rectLoss (coeff ψ) M.effect N.effect =
      EndToEnd.pr ψ M (transposePOVM N) (fun a b => a ≠ b) := by
  have hNN : transposePOVM (transposePOVM N) = N :=
    POVM.ext fun b => Matrix.transpose_transpose (N.effect b)
  rw [← rectLoss_eq_pr, hNN]


/-- Disagreement of lifted measurements depends only on their compressions, even when the two
enlarged systems have different dimensions. -/
theorem rectLoss_isometric {n m : Type} [Fintype n] [Fintype m] (Z : Matrix ι κ ℂ)
    (U : Matrix n ι ℂ) (V : Matrix m κ ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (M : C → Matrix n n ℂ) (N : C → Matrix m m ℂ) :
    rectLoss (U * Z * Vᴴ) M N =
      rectLoss Z (fun a => Uᴴ * M a * U) (fun a => Vᴴ * N a * V) := by
  unfold rectLoss
  rw [← hs_norm_sq, hs_isometric U V hU hV, hs_norm_sq]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := trace_isometric Z U V (M a) (N a)
  rw [trace_mul_comm ((U * Z * Vᴴ)ᴴ), trace_mul_comm Zᴴ] at h
  simpa only [Matrix.mul_assoc] using congrArg Complex.re h

end Papers.LowTotalDegree.StrategyMatrix
