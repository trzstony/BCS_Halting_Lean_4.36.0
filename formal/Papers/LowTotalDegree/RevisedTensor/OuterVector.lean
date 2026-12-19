module

public import Papers.LowTotalDegree.RevisedTensor.OuterSpectrum
import Mathlib.Tactic

/-! Identifying the linear tensor in the outer square with genuine matrix products. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

variable {N I J : Type*} [Fintype N] [DecidableEq N] [Fintype I] [Fintype J]

omit [Fintype J] in
/-- Pulling the first coefficient back to the checked-list index reconstructs the
checked operator itself, because the columns use adjoint coordinates. -/
theorem outerVector_entries (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    (W : J → Matrix N N ℂ) (K : Matrix N N ℂ)
    (G : Matrix I I ℂ) (hG : G.IsHermitian) (hg : ∀ i j, (G i j).im = 0) :
    (((listCoordinate e W)ᴴ ⊗ₖ (G ⊗ₖ (1 : Matrix (N × N) (N × N) ℂ))) *ᵥ
        (fun z : I × (I × (N × N)) => (e z.1 * K * e z.2.1) z.2.2.1 z.2.2.2)) =
      fun z : J × (I × (N × N)) => (W z.1 * K * rotateList G e z.2.1) z.2.2.1 z.2.2.2 := by
  funext z
  obtain ⟨j, k, a, b⟩ := z
  have hs (i : I) : G k i = G i k := by
    have h := congrArg (fun B : Matrix I I ℂ => B k i) hG.eq
    change star (G i k) = G k i at h
    rw [← h]
    apply Complex.ext <;> simp [hg]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.conjTranspose_apply, listCoordinate_star e he W, Matrix.one_apply, Prod.mk.injEq,
    ite_and, hs, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  -- Collapse the identity on the matrix-output indices before reconstructing the lists.
  have hc (i l : I) :
      (∑ x, ∑ y, if a = x then if b = y then
        (W j * e i).trace * G l k * (e i * K * e l) x y else 0 else 0) =
        (W j * e i).trace * G l k * (e i * K * e l) a b := by
    simp
  simp only [hc]
  conv_rhs => rw [← hexp (W j)]
  simp only [rotateList, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  ring

theorem rotate_outer_pair
    (U : Matrix J J ℂ) (V : Matrix I I ℂ) (hU : ∀ i j, (U i j).im = 0) (hV : ∀ i j, (V i j).im = 0)
    (W : J → Matrix N N ℂ) (Z : I → Matrix N N ℂ) (K : Matrix N N ℂ) :
    (U ⊗ₖ (V ⊗ₖ (1 : Matrix (N × N) (N × N) ℂ)))ᴴ *ᵥ (fun p : J × (I × (N × N)) =>
      (W p.1 * K * Z p.2.1) p.2.2.1 p.2.2.2) =
      fun p => (rotateList U W p.1 * K * rotateList V Z p.2.1) p.2.2.1 p.2.2.2 := by
  funext p
  obtain ⟨i, j, a, b⟩ := p
  have hstar (r s : J) : star (U r s) = U r s := by
    apply Complex.ext <;> simp [hU]
  have hstarV (r s : I) : star (V r s) = V r s := by
    apply Complex.ext <;> simp [hV]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, hstar, hstarV,
    Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  simp only [rotateList, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  let g (x y : N) := U s i * V r j * (W s * K * Z r) x y
  have hg (x : N) :
      (∑ y, if a = x then if b = y then g x y else 0 else 0) =
        if a = x then g x b else 0 := by
    split <;> simp_all
  simp only [hg, Finset.sum_ite_eq, Finset.mem_univ, ite_true, g]
  ring

omit [DecidableEq N] in
open scoped Classical in
/-- Applying the same real rotation to both checked-list inputs leaves the history fixed. -/
theorem rotate_checked_history {Q A : Type*} [Fintype Q] [Fintype A]
    (p : Q → ℝ) (L : Q → A → Matrix N N ℂ) (W : I → Matrix N N ℂ)
    (K : Matrix N N ℂ) (U : Matrix I I ℂ) (n : ℕ) :
    let H := CheckPath Q A Unit n
    let D := (1 : Matrix H H ℂ) ⊗ₖ (U ⊗ₖ U)
    let V (z : H × (I × I)) := checkAlong p L n z.1 (W z.2.1 * K * W z.2.2)
    rotateList D V = fun z =>
      checkAlong p L n z.1 (rotateList U W z.2.1 * K * rotateList U W z.2.2) := by
  classical
  dsimp only
  funext ⟨h, i, j⟩
  simp only [rotateList, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, ite_smul, zero_smul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm (U b j)]

set_option maxHeartbeats 700000 in
-- Specialize the three rotations to the actual checked operator tensor.
open scoped Classical in
theorem checked_outer_score_diagonal {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq I]
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    (p : Q → ℝ) (L : Q → A → Matrix N N ℂ) (K : Matrix N N ℂ)
    {P T : Matrix I I ℂ} (hP : P.PosDef) (hT : T.PosDef)
    (hpR : P ∈ realCovariance I) (htR : T ∈ realCovariance I)
    {R : Matrix N N ℂ} (hR : R.IsHermitian)
    (U : Matrix I I ℂ) (hU : ∀ i j, (U i j).im = 0)
    (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1) (d : I → ℝ) (hd : ∀ i, 0 < d i)
    (hspec : Uᴴ * ((CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹) * U = diagonal fun i => (d i : ℂ))
    (n : ℕ) :
    let G := CFC.sqrt P
    let D := G⁻¹ * T * G⁻¹
    let W := covarianceColumn e P
    let Y := listGram e (checkedListPower p L (fun z : I × I => W z.1 * R * W z.2) n)
    let S := listGram e (mixedTestFamily (checkedListPower p L
      (fun z : I × I => rotateList (CFC.sqrt D) W z.1 * R * W z.2) n))
    let W' := rotateList U W
    let μ : I × (I × (N × N)) → ℂ :=
      fun z => (e z.1 * K * e z.2.1) z.2.2.1 z.2.2.2
    weightedScore μ Y S P T ≤
      ∑ z : (CheckPath Q A Unit n × (I × I)) × (I × (N × N)),
        (d z.2.1 / (d z.1.2.1 + d z.1.2.2 + d z.2.1)) *
          Complex.normSq ((checkAlong p L n z.1.1 (W' z.1.2.1 * R * W' z.1.2.2) *
            K * W' z.2.1) z.2.2.1 z.2.2.2) := by
  classical
  let G := CFC.sqrt P
  let D := G⁻¹ * T * G⁻¹
  let W := covarianceColumn e P
  let H := CheckPath Q A Unit n
  let V (j : H × (I × I)) := checkAlong p L n j.1 (W j.2.1 * R * W j.2.2)
  let M := listCoordinate e V
  let μ : I × (I × (N × N)) → ℂ :=
    fun z => (e z.1 * K * e z.2.1) z.2.2.1 z.2.2.2
  let t := (Mᴴ ⊗ₖ (G ⊗ₖ (1 : Matrix (N × N) (N × N) ℂ))) *ᵥ μ
  have hG : G.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hg := sqrt_is_real hpR.1 hpR.2
  have hW : ∀ i, (W i).IsHermitian := rotateList_hermitian G hg e he
  have hbound := checked_outer_fraction e μ p L W hW hR hP hT hpR htR n
  dsimp only at hbound
  have ht : t = fun z : (H × (I × I)) × (I × (N × N)) =>
      (V z.1 * K * W z.2.1) z.2.2.1 z.2.2.2 :=
    outerVector_entries e he hexp V K G hG hg
  have hspec' := outerFraction_spectral (normalized_test_pd hP hT) hl hr d hd hspec t
  have hrot : (threeIndexBasis U)ᴴ *ᵥ t = fun z : (H × (I × I)) × (I × (N × N)) =>
      (checkAlong p L n z.1.1
        (rotateList U W z.1.2.1 * R * rotateList U W z.1.2.2) *
        K * rotateList U W z.2.1) z.2.2.1 z.2.2.2 := by
    let C := (1 : Matrix H H ℂ) ⊗ₖ (U ⊗ₖ U)
    have hc (i j : H × (I × I)) : (C i j).im = 0 := by
      obtain ⟨a, i, k⟩ := i
      obtain ⟨b, j, l⟩ := j
      by_cases hab : a = b
      all_goals simp [C, hab, Complex.mul_im, hU]
    rw [ht]
    change (C ⊗ₖ (U ⊗ₖ (1 : Matrix (N × N) (N × N) ℂ)))ᴴ *ᵥ _ = _
    rw [rotate_outer_pair C U hc hU V W K, rotate_checked_history p L W R U n]
  rw [hrot] at hspec'
  dsimp only
  exact hbound.trans (le_of_eq hspec')

end Papers.LowTotalDegree.RevisedTensor
