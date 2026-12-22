module

public import Papers.LowTotalDegree.BCSHalting.ConditionalVariance
import Mathlib.Tactic

/-! Vector moments for the block-conditioned answer probabilities. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N : Type*} [Fintype N]

noncomputable def vectorSquare (u : N → ℂ) : ℝ := ∑ i, Complex.normSq (u i)

theorem realForm_square_le (D : Matrix N N ℂ) (u : N → ℂ) :
    realForm D u u ^ 2 ≤ vectorSquare u * vectorSquare (D *ᵥ u) := by
  let v := D *ᵥ u
  let z : ℂ := ∑ i, star (u i) * v i
  have hz : |z.re| ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    calc
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
      _ ≤ ∑ i, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = _ := by simp
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset N)
    (fun i => ‖u i‖) (fun i => ‖v i‖)
  simp only [Complex.sq_norm] at hcs
  have hh := pow_le_pow_left₀ (abs_nonneg z.re) hz 2
  rw [sq_abs] at hh
  exact hh.trans hcs

theorem vectorSquare_nonneg (u : N → ℂ) : 0 ≤ vectorSquare u :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem trace_outer_sq (D : Matrix N N ℂ) (u : N → ℂ) :
    (D * vecMulVec u (star u) * Dᴴ).trace.re = vectorSquare (D *ᵥ u) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
  simp only [← Matrix.star_mulVec, dotProduct, Complex.re_sum, Pi.star_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re, vectorSquare]

theorem weighted_vector_deviation {I A : Type*} [Fintype I] [Fintype A]
    (u : I → N → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, vectorSquare (u i) = 1)
    (D : A → Matrix N N ℂ) (X : Matrix N N ℂ)
    (hdom : (X * Xᴴ - ∑ i, (w i : ℂ) • vecMulVec (u i) (star (u i))).PosSemidef)
    (dev : I → ℝ) (a : I → A)
    (hma : ∀ i, dev i ^ 2 ≤ realForm (D (a i)) (u i) (u i) ^ 2) :
    ∑ i, w i * dev i ^ 2 ≤ ∑ b, rectSquare (D b * X) := by
  calc
    _ ≤ ∑ i, w i * ∑ b, vectorSquare (D b *ᵥ u i) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      apply (hma i).trans
      have hh := realForm_square_le (D (a i)) (u i)
      rw [hu i, one_mul] at hh
      exact hh.trans (single_le_sum (fun b _ => vectorSquare_nonneg (D b *ᵥ u i)) (mem_univ _))
    _ = ∑ b, ∑ i, w i * vectorSquare (D b *ᵥ u i) := by simp only [mul_sum]; exact sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun b _ => ?_
      have hh := (Complex.nonneg_iff.mp
        (hdom.mul_mul_conjTranspose_same (D b)).trace_nonneg).1
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
        sub_nonneg, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        trace_outer_sq] at hh
      simpa only [rectSquare_trace_output, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hh

/-- The operator variance bounds the weighted square of the largest
answer probability fluctuation.  A chosen maximizing label is allowed to
depend on the vector, point and block. -/
theorem conditional_vector_variance {I Q S A : Type*}
    [Fintype I] [Fintype Q] [Fintype S] [Fintype A] [DecidableEq N]
    (r : Q → S → ℝ) (p : Q → ℝ)
    (hr : ∀ x s, 0 ≤ r x s) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hweight : ∀ x, ∑ s, r x s = p x)
    (B : S → Q → A → Matrix N N ℂ) (M : Q → A → Matrix N N ℂ)
    (hB₀ : ∀ s x a, (B s x a).PosSemidef) (hB₁ : ∀ s x a, (1 - B s x a).PosSemidef)
    (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, ∑ s, (r x s : ℂ) • B s x a = (p x : ℂ) • M x a)
    (u : I → N → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, vectorSquare (u i) = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hdom : (X * Xᴴ - ∑ i, (w i : ℂ) • vecMulVec (u i) (star (u i))).PosSemidef)
    (dev : Q → S → I → ℝ) (a : Q → S → I → A)
    (hma : ∀ x s i, dev x s i ^ 2 ≤ realForm (B s x (a x s i) - M x (a x s i))
       (u i) (u i) ^ 2) :
    ∑ x, ∑ s, r x s * ∑ i, w i * dev x s i ^ 2 ≤ blockDefect p M X := by
  calc
    _ ≤ ∑ x, ∑ s, r x s * ∑ b, rectSquare ((B s x b - M x b) * X) := by
      refine sum_le_sum fun x _ => sum_le_sum fun s _ => ?_
      exact mul_le_mul_of_nonneg_left
        (weighted_vector_deviation u w hw hu (fun b => B s x b - M x b) X hdom
          (dev x s) (a x s) (hma x s)) (hr x s)
    _ ≤ _ := conditional_operator_variance r p hr hp hp₁ hweight B M hB₀ hB₁ hM havg hX

open scoped Classical in
theorem exists_realForm_max_deviation {A : Type*} [Finite A] [Nonempty A]
    (B M : A → Matrix N N ℂ) (u : N → ℂ) :
    ∃ a, ∀ b, |realForm (B b) u u - realForm (M b) u u| ≤
      |realForm (B a - M a) u u| := by
  let := Fintype.ofFinite A
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (univ : Finset A)
    (fun b => |realForm (B b) u u - realForm (M b) u u|) Finset.univ_nonempty
  exact ⟨a, fun b => by rw [realForm_sub_right]; exact ha b (mem_univ _)⟩

theorem vectorSquare_pos {v : N → ℂ} (hv : v ≠ 0) : 0 < vectorSquare v := by
  classical
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  exact (Complex.normSq_pos.mpr hi).trans_le
    (single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (mem_univ _))

theorem vectorSquare_real_scale (v : N → ℂ) (c : ℝ) :
    vectorSquare ((c : ℂ) • v) = c ^ 2 * vectorSquare v := by
  simp only [vectorSquare, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, ← Finset.mul_sum, pow_two]

/-- Every nonzero column contributes a unit vector in the original range
with its exact squared-norm weight. -/
theorem normalized_column (Z : Matrix N N ℂ) (j : N) (hj : matrixColumn Z j ≠ 0) :
    ∃ u : N → ℂ, vectorSquare u = 1 ∧ (∃ v, Z *ᵥ v = u) ∧
      ((vectorSquare (matrixColumn Z j) : ℝ) : ℂ) • columnOuter u u =
        columnOuter (matrixColumn Z j) (matrixColumn Z j) := by
  classical
  let c := √(vectorSquare (matrixColumn Z j))
  have hc : 0 < c := Real.sqrt_pos.2 (vectorSquare_pos hj)
  have hc2 : c ^ 2 = vectorSquare (matrixColumn Z j) :=
    Real.sq_sqrt (vectorSquare_nonneg _)
  let u : N → ℂ := ((c⁻¹ : ℝ) : ℂ) • matrixColumn Z j
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [show u = _ from rfl, vectorSquare_real_scale, ← hc2]
    field_simp
  · refine ⟨((c⁻¹ : ℝ) : ℂ) • Pi.single j 1, ?_⟩
    rw [Matrix.mulVec_smul]
    congr 1
    ext i
    simp [Matrix.mulVec, dotProduct, matrixColumn, Pi.single_apply, mul_ite]
  · have hcs : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have hstar : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal _
    ext i k
    simp only [columnOuter, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      u, Pi.smul_apply, smul_eq_mul, star_mul, ← hc2,
      Complex.ofReal_pow, Complex.ofReal_inv]
    rw [star_inv₀, hstar]
    field_simp

end Papers.LowTotalDegree.BCSHalting
