module

public import Papers.LowTotalDegree.RevisedTensor.CovarianceFeasible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! A complete Hermitian orthonormal basis for the covariance construction. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable (N : Type*) [Fintype N] [DecidableEq N]

/-- The real subspace of self-adjoint matrices. -/
noncomputable abbrev HermitianSpace := selfAdjoint.submodule ℝ (Matrix N N ℂ)

/-- We index a real basis of the Hermitian matrices by their real dimension. -/
noncomputable abbrev HermitianIndex := Fin (Module.finrank ℝ (HermitianSpace N))

omit [DecidableEq N] in
/-- Trace of a product of Hermitian matrices is real, without commutation. -/
lemma trace_mul_hermitian_im {A B : Matrix N N ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have hh := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hh
  linarith

omit [DecidableEq N] in
set_option linter.style.haveILetI false in
/-- A real orthonormal basis spans every complex matrix over the complex field. -/
theorem exists_complete_hermitian_basis :
    ∃ e : HermitianIndex N → Matrix N N ℂ,
      (∀ i, (e i).IsHermitian) ∧
      (∀ i j, (e i * e j).trace = if i = j then 1 else 0) ∧
      ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X := by
  classical
  letI : NormedAddCommGroup (Matrix N N ℂ) :=
    Matrix.toMatrixNormedAddCommGroup N (1 : Matrix N N ℂ) Matrix.PosDef.one
  letI : InnerProductSpace ℂ (Matrix N N ℂ) :=
    Matrix.toMatrixInnerProductSpace N _ Matrix.PosSemidef.one
  letI : InnerProductSpace ℝ (Matrix N N ℂ) :=
    InnerProductSpace.rclikeToReal ℂ _
  let b := stdOrthonormalBasis ℝ (HermitianSpace N)
  let e : HermitianIndex N → Matrix N N ℂ := fun i => b i
  have he (i) : (e i).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (b i).property
  have hinner (i) (Y : HermitianSpace N) :
      inner ℝ (b i) Y = ((Y.val * e i).trace).re := by
    change ((Y.val * 1 * (e i)ᴴ).trace).re = _
    rw [mul_one, (he i).eq]
  have hreal (Y : Matrix N N ℂ) (hY : Y.IsHermitian) :
      (∑ i, (Y * e i).trace • e i) = Y := by
    let y : HermitianSpace N := ⟨Y, Matrix.isHermitian_iff_isSelfAdjoint.mp hY⟩
    have h := congrArg (HermitianSpace N).subtype (b.sum_repr' y)
    simp only [map_sum, map_smul, hinner] at h
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h
    have hv : (((Y * e i).trace.re : ℝ) : ℂ) = (Y * e i).trace :=
      Complex.ext rfl (by simp [trace_mul_hermitian_im N hY (he i)])
    change (Y * e i).trace • e i = ((Y * e i).trace.re : ℂ) • e i
    rw [hv]
  refine ⟨e, he, ?_, ?_⟩
  · intro i j
    have h := hinner j (b i)
    rw [b.inner_eq_ite] at h
    apply Complex.ext
    · simpa only [apply_ite Complex.re, Complex.one_re, Complex.zero_re, eq_comm] using h.symm
    · simpa only [apply_ite Complex.im, Complex.one_im, Complex.zero_im, ite_self] using
        trace_mul_hermitian_im N (he i) (he j)
  · intro X
    let H : Matrix N N ℂ := (1 / 2 : ℂ) • (X + Xᴴ)
    let K : Matrix N N ℂ := (-(Complex.I) / 2) • (X - Xᴴ)
    have hH : H.IsHermitian := by
      change Hᴴ = H
      simp [H, Matrix.conjTranspose_smul, add_comm]
    have hK : K.IsHermitian := by
      change Kᴴ = K
      simp only [K, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, map_div₀, map_neg, map_ofNat,
        Complex.star_def, Complex.conj_I, neg_neg]
      rw [← neg_sub X Xᴴ, smul_neg, neg_div, neg_smul]
    have hX : H + Complex.I • K = X := by
      ext i j
      simp only [H, K, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -((X i j - Xᴴ i j) / 2) * Complex.I_sq
    calc
      _ = (∑ i, (H * e i).trace • e i) + Complex.I • (∑ i, (K * e i).trace • e i) := by
        nth_rw 1 [← hX]
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, smul_eq_mul]
      _ = X := by rw [hreal H hH, hreal K hK, hX]


variable {N}
variable {J : Type*} [Fintype J]

/-- Resolving the identity at a matrix unit. The factors are in the order
used for a matrix product, so the adjoint is already incorporated. -/
theorem hermitian_basis_entries (e : J → Matrix N N ℂ)
    (hexp : ∀ X : Matrix N N ℂ, (∑ a, (X * e a).trace • e a) = X)
    (i j k l : N) :
    (∑ a, e a i j * e a k l) = if i = l ∧ j = k then 1 else 0 := by
  have h := congrArg (fun M : Matrix N N ℂ => M i j) (hexp (Matrix.single l k 1))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_single_mul,
    one_mul] at h
  rw [Matrix.single_apply] at h
  simpa only [mul_comm, eq_comm] using h

/-- The completeness contraction used to compute the marginal of identity covariance. -/
theorem hermitian_basis_sandwich (e : J → Matrix N N ℂ)
    (hexp : ∀ X : Matrix N N ℂ, (∑ a, (X * e a).trace • e a) = X)
    (X : Matrix N N ℂ) :
    (∑ a, e a * X * e a) = X.trace • (1 : Matrix N N ℂ) := by
  ext i l
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
  calc
    _ = ∑ k, ∑ j, X j k * ∑ a, e a i j * e a k l := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp only [Finset.mul_sum]
      exact sum_congr rfl fun a _ => by ring
    _ = _ := by
      simp only [hermitian_basis_entries e hexp, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split_ifs with h
      · subst l
        simp [Matrix.trace, mul_ite, eq_comm]
      · simp [h]

/-- Identity covariance has marginal dimension times the identity. -/
theorem hermitian_basis_identity_marginal [DecidableEq J] (e : J → Matrix N N ℂ)
    (hexp : ∀ X : Matrix N N ℂ, (∑ a, (X * e a).trace • e a) = X) :
    covarianceMarginal e (1 : Matrix J J ℂ) =
      (Fintype.card N : ℂ) • (1 : Matrix N N ℂ) := by
  calc
    _ = ∑ a, e a * 1 * e a := by
      simp [covarianceMarginal, Matrix.one_apply]
    _ = _ := by simpa only [mul_one, Matrix.trace_one] using hermitian_basis_sandwich e hexp 1


omit [DecidableEq N] in
/-- A concrete rank-one covariance for a Hermitian singleton, without strict positivity. -/
theorem hermitian_basis_singleton (e : J → Matrix N N ℂ)
    (he : ∀ a, (e a).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ a, (X * e a).trace • e a) = X)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    let v : J → ℂ := fun a => (X * e a).trace
    let P := vecMulVec v v
    P ∈ realCovariance J ∧ covarianceMarginal e P = X * X := by
  dsimp only
  let v : J → ℂ := fun a => (X * e a).trace
  change vecMulVec v v ∈ realCovariance J ∧ covarianceMarginal e (vecMulVec v v) = X * X
  have hr (a : J) : (v a).im = 0 := trace_mul_hermitian_im N hX (he a)
  have hs : star v = v := by
    funext a
    apply Complex.ext
    · simp
    · simp [hr]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [hs] using Matrix.posSemidef_vecMulVec_self_star v
  · intro i j
    simp [Matrix.vecMulVec, Complex.mul_im, hr]
  · have h := congrArg (fun Y : Matrix N N ℂ => Y * Y) (hexp X)
    rw [← h]
    simp only [covarianceMarginal, Matrix.vecMulVec, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    change (v k * v j) • (e k * e j) = (v j * v k) • (e k * e j)
    rw [mul_comm (v j) (v k)]


omit [DecidableEq N] in
/-- Trace-norm Parseval in adjoint-invariant coordinates. -/
theorem hermitian_basis_parseval (e : J → Matrix N N ℂ)
    (he : ∀ a, (e a).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ a, (X * e a).trace • e a) = X)
    (X : Matrix N N ℂ) :
    (∑ a, Complex.normSq (X * e a).trace) = (Xᴴ * X).trace.re := by
  have ht (a : J) : (Xᴴ * e a).trace = star (X * e a).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (he a).eq,
      Matrix.trace_mul_comm]
  rw [← congrArg (fun Y : Matrix N N ℂ => (Xᴴ * Y).trace.re) (hexp X)]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Complex.re_sum, ht, Complex.star_def]
  exact sum_congr rfl fun a _ => by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

omit [DecidableEq N] [Fintype J] in
/-- Matrix-entry probes are a finite resolving subfamily of the unit-vector probes. -/
theorem hermitian_basis_entry_probes [DecidableEq J] (e : J → Matrix N N ℂ)
    (he : ∀ a, (e a).IsHermitian)
    (hortho : ∀ a b, (e a * e b).trace = if a = b then 1 else 0)
    (a b : J) :
    (∑ k : N × N, star (e a k.1 k.2) * e b k.1 k.2) =
      if a = b then 1 else 0 := by
  have hstar (i j : N) : star (e a i j) = e a j i :=
    congrFun (congrFun (he a).eq j) i
  calc
    _ = (e a * e b).trace := by
      simp only [Fintype.sum_prod_type, hstar, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [Finset.sum_comm]
    _ = _ := hortho a b


omit [DecidableEq N] in
/-- The coefficient norm of a product-vector probe factors into the two vector norms. -/
theorem hermitian_basis_product_probe (e : J → Matrix N N ℂ)
    (he : ∀ a, (e a).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ a, (X * e a).trace • e a) = X)
    (v w : N → ℂ) :
    (∑ a, Complex.normSq (star v ⬝ᵥ (e a *ᵥ w))) =
      (∑ i, Complex.normSq (v i)) * (∑ i, Complex.normSq (w i)) := by
  let X := vecMulVec w (star v)
  have ht (a : J) : (X * e a).trace = star v ⬝ᵥ (e a *ᵥ w) := by
    rw [trace_mul_comm, show X = vecMulVec w (star v) from rfl, Matrix.mul_vecMulVec,
      Matrix.trace_vecMulVec, dotProduct_comm]
  simp only [← ht, hermitian_basis_parseval e he hexp X]
  have htr : (Xᴴ * X).trace =
      (star w ⬝ᵥ w) * (star v ⬝ᵥ v) := by
    have hX : Xᴴ = vecMulVec v (star w) := by
      ext i j
      simp [X, Matrix.conjTranspose_apply, Matrix.vecMulVec, mul_comm]
    rw [hX, show X = vecMulVec w (star v) from rfl, Matrix.vecMulVec_mul_vecMulVec]
    simp only [Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm v]
  rw [htr]
  have hn (x : N → ℂ) : star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_sum]
  rw [hn, hn, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

end Papers.LowTotalDegree.RevisedTensor
