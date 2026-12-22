module

public import Papers.LowTotalDegree.RevisedTensor.RealSpectrum
import Mathlib.Tactic

/-! Hermitian covariance columns and their two-position tensor. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

variable {I N : Type*} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]

omit [Fintype I] [DecidableEq I] in
lemma transpose_eq_of_real_hermitian {A : Matrix I I ℂ} (hA : A.IsHermitian)
    (h : ∀ i j, (A i j).im = 0) : Aᵀ = A := by
  ext i j
  have he := congrArg (fun B : Matrix I I ℂ => B i j) hA.eq
  apply Complex.ext
  · simpa using congrArg Complex.re he
  · simp [h]

omit [Fintype I] [DecidableEq I] in
lemma real_of_hermitian_symmetric {A : Matrix I I ℂ}
    (hA : A.IsHermitian) (ht : Aᵀ = A) : ∀ i j, (A i j).im = 0 := by
  intro i j
  have e := congrArg (fun B : Matrix I I ℂ => (B i j).im) hA.eq
  have t := congrArg (fun B : Matrix I I ℂ => (B i j).im) ht
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at e
  simp only [Matrix.transpose_apply] at t
  linarith

set_option linter.unusedDecidableInType false in
/-- Uniqueness of the positive square root preserves symmetry. -/
theorem sqrt_transpose_eq {A : Matrix I I ℂ} (hA : A.PosSemidef) (h : Aᵀ = A) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  symm
  refine (CFC.sqrt_eq_iff A _ hA.nonneg (CFC.sqrt_nonneg A).posSemidef.transpose.nonneg).2 ?_
  rw [← Matrix.transpose_mul, CFC.sqrt_mul_sqrt_self A, h]

set_option linter.unusedDecidableInType false in
/-- Real PSD inputs have real positive square roots. -/
theorem sqrt_is_real {A : Matrix I I ℂ} (hA : A.PosSemidef)
    (h : ∀ i j, (A i j).im = 0) : ∀ i j, (CFC.sqrt A i j).im = 0 := by
  exact real_of_hermitian_symmetric (CFC.sqrt_nonneg A).posSemidef.isHermitian
    (sqrt_transpose_eq hA (transpose_eq_of_real_hermitian hA.isHermitian h))

/-- The normalized auxiliary test lies in the real subspace without a
commutation assumption on the two original matrices. -/
theorem normalized_test_real {P T : Matrix I I ℂ} (hP : P.PosSemidef) (hT : T.PosSemidef)
    (hp : ∀ i j, (P i j).im = 0) (ht : ∀ i j, (T i j).im = 0) :
    ∃ D : Matrix I I ℝ, (CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹ = D.map Complex.ofReal := by
  let R := (CFC.sqrt P)⁻¹
  let A := R * T * R
  have hr : Rᴴ = R := (CFC.sqrt_nonneg P).posSemidef.inv.isHermitian.eq
  have hrt : Rᵀ = R := by
    simp only [R, Matrix.transpose_nonsing_inv,
      sqrt_transpose_eq hP (transpose_eq_of_real_hermitian hP.isHermitian hp)]
  have hAH : A.IsHermitian := by
    change (R * T * R)ᴴ = R * T * R
    simp only [Matrix.conjTranspose_mul, hr, hT.isHermitian.eq, Matrix.mul_assoc]
  have hAT : Aᵀ = A := by
    simp only [A, Matrix.transpose_mul, hrt, transpose_eq_of_real_hermitian hT.isHermitian ht,
      Matrix.mul_assoc]
  refine ⟨A.map Complex.re, ?_⟩
  change A = (A.map Complex.re).map Complex.ofReal
  ext i j
  exact Complex.ext rfl (real_of_hermitian_symmetric hAH hAT i j)

/-- Build the columns of the covariance factor in the specified Hermitian basis. -/
noncomputable def covarianceColumn (e : I → Matrix N N ℂ) (P : Matrix I I ℂ) :
    I → Matrix N N ℂ :=
  rotateList (CFC.sqrt P) e

/-- M9 with the actual covariance columns and basis pair tensor.
No extra reflection or real-spectral-factor hypotheses are needed. -/
theorem weightedScore_covariance_self (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian) {P T : Matrix I I ℂ} (hP : P.PosDef) (hT : T.PosDef)
    (hp : ∀ i j, (P i j).im = 0) (ht : ∀ i j, (T i j).im = 0)
    (K : Matrix N N ℂ) (hK : K.IsHermitian) :
    let μ : I × (I × (N × N)) → ℂ := fun p =>
      pairProduct e K p.1 p.2.1 p.2.2.1 p.2.2.2
    let W := covarianceColumn e P
    weightedScore μ P T P T =
      (∑ p : I × (I × (N × N)),
        Complex.normSq (pairProduct W K p.1 p.2.1 p.2.2.1 p.2.2.2)) / 2 := by
  dsimp only
  obtain ⟨D, hD⟩ := normalized_test_real hP.posSemidef hT.posSemidef hp ht
  let G := CFC.sqrt P
  have hG : Gᴴ = G := (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq
  have hreal := sqrt_is_real hP.posSemidef hp
  refine weightedScore_self_real_pair _ hP hT D hD _ (rotateList_hermitian G hreal e he) K hK ?_
  have hC : (jointIndex (O := N × N) G G)ᴴ = jointIndex G G := by
    simp only [jointIndex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hG]
  simpa only [hC] using rotate_pair_product G hreal e K

omit [DecidableEq I] [DecidableEq N] in
/-- The marginal is a linear function of the covariance entries, rather than
a nonlinear function of the square root used to represent the columns. -/
noncomputable def covarianceMarginal (e : I → Matrix N N ℂ) (P : Matrix I I ℂ) :
    Matrix N N ℂ :=
  ∑ j, ∑ k, P j k • (e j * e k)

omit [DecidableEq I] [DecidableEq N] in
theorem rotateList_marginal (e : I → Matrix N N ℂ) (F : Matrix I I ℂ) :
    (∑ i, rotateList F e i * rotateList F e i) = covarianceMarginal e (F * Fᵀ) := by
  simp only [rotateList, covarianceMarginal, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_smul]
  calc
    _ = ∑ k, ∑ j, ∑ i, (F k i * F j i) • (e j * e k) := by
      calc
        _ = ∑ k, ∑ i, ∑ j, (F k i * F j i) • (e j * e k) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      rw [mul_comm]

omit [DecidableEq N] in
/-- The Hermitian columns of a real covariance have exactly its linear marginal. -/
theorem covarianceColumn_marginal (e : I → Matrix N N ℂ) {P : Matrix I I ℂ}
    (hP : P.PosSemidef) (hp : ∀ i j, (P i j).im = 0) :
    (∑ i, covarianceColumn e P i * covarianceColumn e P i) = covarianceMarginal e P := by
  classical
  unfold covarianceColumn
  rw [rotateList_marginal, sqrt_transpose_eq hP (transpose_eq_of_real_hermitian hP.isHermitian hp),
    CFC.sqrt_mul_sqrt_self P]

omit [DecidableEq N] in
/-- Hilbert–Schmidt weight is the squared Euclidean norm of the matrix entries. -/
theorem hsSquare_eq_entry_sum (B : Matrix N N ℂ) :
    hsSquare B = ∑ p : N × N, Complex.normSq (B p.1 p.2) := by
  simp only [hsSquare, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq N] in
/-- For (M8) and (M9), the rank-list pair weight is the weighted trace
pairing of their two marginals. This calculation also holds for singular covariances. -/
theorem mixed_covariance_pair_trace (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian) {P Y : Matrix I I ℂ}
    (hP : P.PosSemidef) (hY : Y.PosSemidef)
    (hp : ∀ i j, (P i j).im = 0) (hy : ∀ i j, (Y i j).im = 0)
    (K : Matrix N N ℂ) (hK : K.IsHermitian) :
    (∑ i, ∑ j, hsSquare (covarianceColumn e Y i * K * covarianceColumn e P j)) =
      (K * covarianceMarginal e Y * K * covarianceMarginal e P).trace.re := by
  classical
  let V := covarianceColumn e Y
  let W := covarianceColumn e P
  have hV : ∀ i, (V i).IsHermitian := rotateList_hermitian _ (sqrt_is_real hY hy) e he
  have hW : ∀ i, (W i).IsHermitian := rotateList_hermitian _ (sqrt_is_real hP hp) e he
  have hterm (i j : I) : hsSquare (V i * K * W j) =
      (K * (V i * V i) * K * (W j * W j)).trace.re := by
    simp only [hsSquare, Matrix.conjTranspose_mul, (hV _).eq, (hW _).eq, hK.eq]
    have h : W j * (K * V i) * (V i * K * W j) =
        W j * (K * (V i * V i) * K * W j) := by simp only [Matrix.mul_assoc]
    rw [h, Matrix.trace_mul_comm (W j), Matrix.mul_assoc _ (W j) (W j)]
  change (∑ i, ∑ j, hsSquare (V i * K * W j)) = _
  rw [← covarianceColumn_marginal e hP hp, ← covarianceColumn_marginal e hY hy]
  change _ = (K * (∑ i, V i * V i) * K * (∑ j, W j * W j)).trace.re
  simp only [hterm, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_comm

/-- The operator-level diagonal payoff equals half the trace Gram score. -/
theorem weightedScore_covariance_self_trace (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian) {P T : Matrix I I ℂ} (hP : P.PosDef) (hT : T.PosDef)
    (hp : ∀ i j, (P i j).im = 0) (ht : ∀ i j, (T i j).im = 0)
    (K : Matrix N N ℂ) (hK : K.IsHermitian) :
    let μ : I × (I × (N × N)) → ℂ := fun p =>
      pairProduct e K p.1 p.2.1 p.2.2.1 p.2.2.2
    weightedScore μ P T P T =
      (K * covarianceMarginal e P * K * covarianceMarginal e P).trace.re / 2 := by
  dsimp only
  rw [weightedScore_covariance_self e he hP hT hp ht K hK]
  simp only [Fintype.sum_prod_type]
  have h := mixed_covariance_pair_trace e he hP.posSemidef hP.posSemidef hp hp K hK
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [hsSquare_eq_entry_sum, Fintype.sum_prod_type, pairProduct]

/-- The matrix-fraction upper bound (M8), written as a trace of the actual
covariance marginals. In particular the challenger covariances can be singular. -/
theorem weightedScore_covariance_upper (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian) {Y S P T : Matrix I I ℂ}
    (hY : Y.PosSemidef) (hS : S.PosSemidef) (hP : P.PosDef) (hT : T.PosDef)
    (hy : ∀ i j, (Y i j).im = 0) (hp : ∀ i j, (P i j).im = 0)
    (K : Matrix N N ℂ) (hK : K.IsHermitian) :
    let μ : I × (I × (N × N)) → ℂ := fun p =>
      pairProduct e K p.1 p.2.1 p.2.2.1 p.2.2.2
    0 ≤ weightedScore μ Y S P T ∧
    weightedScore μ Y S P T ≤
      (K * covarianceMarginal e Y * K * covarianceMarginal e P).trace.re := by
  let μ : I × (I × (N × N)) → ℂ := fun p =>
    pairProduct e K p.1 p.2.1 p.2.2.1 p.2.2.2
  let B := secondIndex (O := N × N) P
  let C := jointIndex (O := N × N) (CFC.sqrt Y) (CFC.sqrt P)
  let H := jointIndex (O := N × N) Y P⁻¹
  have hL := weightedScore_bounds μ hY hS hP hT
  refine ⟨hL.1, hL.2.trans_eq ?_⟩
  have hPdet := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hB : Bᴴ * H * B = jointIndex (O := N × N) Y P := by
    simp only [B, H, secondIndex, jointIndex, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, hP.isHermitian.eq, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_nonsing_inv P hPdet]
  have hC : Cᴴ = C := by
    simp only [C, jointIndex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (CFC.sqrt_nonneg Y).posSemidef.isHermitian.eq,
      (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq]
  have hCC : Cᴴ * C = jointIndex (O := N × N) Y P := by
    rw [hC]
    simp only [C, jointIndex, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self Y, CFC.sqrt_mul_sqrt_self P]
  have hdot : star (B *ᵥ μ) ⬝ᵥ (H *ᵥ (B *ᵥ μ)) = star (C *ᵥ μ) ⬝ᵥ (C *ᵥ μ) := by
    simp only [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hB, hCC]
  have hrot : C *ᵥ μ = fun p =>
      (covarianceColumn e Y p.1 * K * covarianceColumn e P p.2.1) p.2.2.1 p.2.2.2 := by
    rw [← hC]
    exact rotate_pair_mixed _ _ (sqrt_is_real hY hy) (sqrt_is_real hP.posSemidef hp) e e K
  change (star (B *ᵥ μ) ⬝ᵥ (H *ᵥ (B *ᵥ μ))).re = _
  rw [hdot, hrot]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Fintype.sum_prod_type]
  rw [← mixed_covariance_pair_trace e he hP.posSemidef hY hp hy K hK]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [hsSquare_eq_entry_sum, Fintype.sum_prod_type]

omit [Fintype I] [DecidableEq I] in
/-- Under the two marginal constraints and unit state trace, the mixed trace
benchmark in (M8) is nonnegative and at most one. -/
theorem covariance_trace_bounds {X A B : Matrix N N ℂ} (hX : X.PosDef)
    (hn : (X * X).trace.re = 1) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : (X * X - A).PosSemidef) (hb : (X * X - B).PosSemidef) :
    0 ≤ (X⁻¹ * A * X⁻¹ * B).trace.re ∧ (X⁻¹ * A * X⁻¹ * B).trace.re ≤ 1 := by
  let K := X⁻¹
  have hK : Kᴴ = K := hX.posSemidef.inv.isHermitian.eq
  have hdet := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hI : K * (X * X) * K = 1 := by
    rw [← Matrix.mul_assoc K X X, show K * X = 1 from Matrix.nonsing_inv_mul X hdet,
      Matrix.one_mul, show X * K = 1 from Matrix.mul_nonsing_inv X hdet]
  have hnonneg := hA.conjTranspose_mul_mul_same K
  rw [hK] at hnonneg
  have hcap := ha.conjTranspose_mul_mul_same K
  rw [hK, Matrix.mul_sub, Matrix.sub_mul, hI] at hcap
  refine ⟨Comparison.re_trace_mul_nonneg hnonneg hB, ?_⟩
  have h₁ := Comparison.re_trace_mul_nonneg hcap hB
  have h₂ := hb.trace_nonneg
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h₁
  have h₃ := (Complex.nonneg_iff.mp h₂).1
  simp only [Matrix.trace_sub, Complex.sub_re, hn] at h₃
  change (K * A * K * B).trace.re ≤ 1
  linarith

end Papers.LowTotalDegree.RevisedTensor
