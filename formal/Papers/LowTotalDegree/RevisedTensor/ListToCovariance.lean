module

public import Papers.LowTotalDegree.RevisedTensor.ChallengerProbe
public import Papers.LowTotalDegree.RevisedTensor.CovarianceFeasible
import Mathlib.Tactic

/-! Real covariances of complex lists that are closed under adjoints. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N I J : Type*} [Fintype N] [Fintype I] [Fintype J]

/-- The columns are coordinates of the adjoints, matching the manuscript. -/
noncomputable def listCoordinate (e : I → Matrix N N ℂ) (W : J → Matrix N N ℂ) :
    Matrix I J ℂ := of fun i j => ((W j)ᴴ * e i).trace

noncomputable def listGram (e : I → Matrix N N ℂ) (W : J → Matrix N N ℂ) :
    Matrix I I ℂ := listCoordinate e W * (listCoordinate e W)ᴴ

omit [Fintype I] [Fintype J] in
theorem listCoordinate_reflect (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (W : J → Matrix N N ℂ) (r : J → J) (hr : ∀ j, W (r j) = (W j)ᴴ)
    (i : I) (j : J) :
    listCoordinate e W i (r j) = star (listCoordinate e W i j) := by
  simp only [listCoordinate, Matrix.of_apply, hr, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (he i).eq,
    Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

omit [Fintype I] in
theorem listGram_real (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (W : J → Matrix N N ℂ) (r : J ≃ J) (hr : ∀ j, W (r j) = (W j)ᴴ) :
    listGram e W ∈ realCovariance I := by
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose _, ?_⟩
  intro i k
  let C := listCoordinate e W
  have h (j : J) : C i (r j) * star (C k (r j)) = star (C i j * star (C k j)) := by
    simp only [C, listCoordinate_reflect e he W r hr, star_mul]
    exact mul_comm _ _
  have hs : star (listGram e W i k) = listGram e W i k := by
    change (starRingEnd ℂ) (∑ j, C i j * star (C k j)) = _
    rw [map_sum]
    calc
      _ = ∑ j, C i (r j) * star (C k (r j)) := sum_congr rfl fun j _ => (h j).symm
      _ = ∑ j, C i j * star (C k j) := Fintype.sum_equiv r _ _ fun _ => rfl
  have him := congrArg Complex.im hs
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem listGram_mass (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    (W : J → Matrix N N ℂ) : (listGram e W).trace.re = ∑ j, rectSquare (W j) := by
  simp only [listGram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_
    ((hermitian_basis_parseval e he hexp (W j)ᴴ).trans (rectSquare_adjoint (W j)))
  refine sum_congr rfl fun i _ => ?_
  simp only [listCoordinate, Matrix.of_apply, Complex.star_def]
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

omit [Fintype I] [Fintype J] in
theorem listCoordinate_star (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (W : J → Matrix N N ℂ) (i : I) (j : J) :
    star (listCoordinate e W i j) = (W j * e i).trace := by
  change star ((W j)ᴴ * e i).trace = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (he i).eq, Matrix.trace_mul_comm]

theorem listGram_marginal (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    (W : J → Matrix N N ℂ) :
    covarianceMarginal e (listGram e W) = ∑ j, (W j)ᴴ * W j := by
  let C := listCoordinate e W
  have h (i : I) (j : J) : star (C i j) = (W j * e i).trace := listCoordinate_star e he W i j
  calc
    _ = ∑ i, ∑ j, ∑ k, (C i j * star (C k j)) • (e i * e k) := by
      simp only [covarianceMarginal, listGram, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.sum_smul, C]
      exact sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, (C i j * star (C k j)) • (e i * e k) := Finset.sum_comm
    _ = ∑ j, (∑ i, C i j • e i) * (∑ k, star (C k j) • e k) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
      rw [mul_comm]
    _ = _ := by
      simp only [h]
      change (∑ j, (∑ i, ((W j)ᴴ * e i).trace • e i) *
        (∑ k, (W j * e k).trace • e k)) = _
      simp only [hexp]

/-- Rayleigh evaluation of a rectangular Gram matrix, even for singular lists. -/
theorem realForm_rect_gram (C : Matrix I J ℂ) (v : I → ℂ) :
    realForm (C * Cᴴ) v v = ∑ j, Complex.normSq (star v ⬝ᵥ fun i => C i j) := by
  have hl (j : J) : (star v ᵥ* C) j = star v ⬝ᵥ fun i => C i j := rfl
  have hr : Cᴴ *ᵥ v = star (star v ᵥ* C) := by
    rw [Matrix.star_vecMul, star_star]
  rw [realForm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hr]
  change (∑ j, (star v ᵥ* C) j * star ((star v ᵥ* C) j)).re = _
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hl, mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- The probe vector is evaluated on the original operators, not on the
artificial square-root columns of their Gram matrix. -/
noncomputable def operatorProbe (e : I → Matrix N N ℂ) (v w : N → ℂ) : I → ℂ :=
  fun i => star v ⬝ᵥ (e i *ᵥ w)

theorem listGram_probe (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    (W : J → Matrix N N ℂ) (v w : N → ℂ) :
    coefficientProbe (operatorProbe e v w) (listGram e W) =
      ∑ j, Complex.normSq (star v ⬝ᵥ (W j *ᵥ w)) := by
  rw [coefficientProbe_apply, listGram, realForm_rect_gram]
  refine sum_congr rfl fun j _ => ?_
  have hh : star (operatorProbe e v w) ⬝ᵥ (fun i => listCoordinate e W i j) =
      star (star v ⬝ᵥ (W j *ᵥ w)) := by
    have helem (i : I) : ((W j)ᴴ * e i).trace = star (W j * e i).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (he i).eq,
        Matrix.trace_mul_comm]
    conv_rhs => rw [← hexp (W j)]
    change (star (operatorProbe e v w) ⬝ᵥ fun i => listCoordinate e W i j) =
      (starRingEnd ℂ) (star v ⬝ᵥ ((∑ i, (W j * e i).trace • e i) *ᵥ w))
    simp only [listCoordinate, Matrix.of_apply, Matrix.sum_mulVec, Matrix.smul_mulVec,
      dotProduct_sum, dotProduct_smul, smul_eq_mul, map_sum, map_mul, helem]
    unfold dotProduct
    refine sum_congr rfl fun i _ => ?_
    exact mul_comm _ _
  rw [hh, Complex.star_def, Complex.normSq_conj]


omit [Fintype N] in
theorem covarianceBilinear_rect (e : I → Matrix N N ℂ)
    (B : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ →ₗ[ℂ] ℂ) (C : Matrix I J ℂ) :
    covarianceBilinear e B (C * Cᴴ) =
      ∑ j, (B (∑ i, C i j • e i) (∑ k, star (C k j) • e k)).re := by
  change (∑ i, ∑ k, (C * Cᴴ) i k * B (e i) (e k)).re = _
  simp only [← Complex.re_sum, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  calc
    _ = ∑ i, ∑ j, ∑ k, (C i j * star (C k j)) * B (e i) (e k) :=
      sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, (C i j * star (C k j)) * B (e i) (e k) := Finset.sum_comm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

theorem listGram_defect {Q A : Type*} [Fintype Q] [Fintype A]
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    (W : J → Matrix N N ℂ) :
    blockCovarianceDefect e p M (listGram e W) = ∑ j, blockDefect p M (W j) := by
  let C := listCoordinate e W
  have h (i : I) (j : J) : star (C i j) = (W j * e i).trace := listCoordinate_star e he W i j
  change covarianceBilinear e (blockDefectForm p M) (C * Cᴴ) = _
  rw [covarianceBilinear_rect]
  simp only [h]
  change (∑ j, (blockDefectForm p M (∑ i, ((W j)ᴴ * e i).trace • e i)
    (∑ k, (W j * e k).trace • e k)).re) = _
  simp only [hexp]
  apply sum_congr rfl
  intro j _
  simp only [blockDefectForm, LinearMap.mk₂_apply, blockDefect, hsSquare, Complex.sub_re,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]


omit [Fintype I] in
theorem listGram_reindex {K : Type*} [Fintype K] (e : I → Matrix N N ℂ)
    (W : J → Matrix N N ℂ) (r : K ≃ J) : listGram e (W ∘ r) = listGram e W := by
  ext i j
  simp only [listGram, listCoordinate, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Function.comp_apply]
  exact Fintype.sum_equiv r _ _ fun _ => rfl

omit [Fintype I] in
theorem listGram_union {K : Type*} [Fintype K] (e : I → Matrix N N ℂ)
    (W : J → Matrix N N ℂ) (V : K → Matrix N N ℂ) :
    listGram e (Sum.elim W V) = listGram e W + listGram e V := by
  ext i j
  simp only [listGram, listCoordinate, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply]

theorem listCoordinate_covarianceColumn [DecidableEq I] (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    {T : Matrix I I ℂ} (hT : T ∈ realCovariance I) :
    listCoordinate e (covarianceColumn e T) = CFC.sqrt T := by
  ext i j
  have hh := rotateList_hermitian (CFC.sqrt T) (sqrt_is_real hT.1 hT.2) e he j
  change ((rotateList (CFC.sqrt T) e j)ᴴ * e i).trace = _
  rw [hh.eq]
  simp only [rotateList,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ho,
    mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, ite_true]

theorem listGram_covarianceColumn [DecidableEq I] (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    {T : Matrix I I ℂ} (hT : T ∈ realCovariance I) :
    listGram e (covarianceColumn e T) = T := by
  rw [listGram, listCoordinate_covarianceColumn e he ho hT,
    (CFC.sqrt_nonneg T).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ hT.1.nonneg]

end Papers.LowTotalDegree.RevisedTensor
