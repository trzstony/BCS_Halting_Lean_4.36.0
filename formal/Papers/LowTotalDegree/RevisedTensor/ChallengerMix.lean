module

public import Papers.LowTotalDegree.RevisedTensor.ChallengerCovariance
import Mathlib.Tactic

/-! The selected test is the Gram of one real mixture of the selected columns. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N I : Type*} [Fintype N] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem listCoordinate_real_mix (e : I → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) (F : Matrix I I ℂ) (hF : ∀ i j, (F i j).im = 0) :
    listCoordinate e (rotateList F W) = listCoordinate e W * F := by
  ext i j
  have hr (k : I) : star (F k j) = F k j := by
    apply Complex.ext
    · simp
    · simp [hF]
  simp only [listCoordinate, Matrix.of_apply, rotateList, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, hr, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Matrix.mul_apply]
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- The precise covariance identity required by the mixed-input bound. -/
theorem mixed_covarianceColumn_gram (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    {P T : Matrix I I ℂ} (hP : P.PosDef)
    (hp : P ∈ realCovariance I) (hT : T ∈ realCovariance I) :
    let D := (CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹
    let B := rotateList (CFC.sqrt D) (covarianceColumn e P)
    listGram e B = T := by
  let G := CFC.sqrt P
  let D := G⁻¹ * T * G⁻¹
  have hD : D.PosSemidef := by
    have hGi : (G⁻¹).IsHermitian := (CFC.sqrt_nonneg P).posSemidef.inv.isHermitian
    simpa only [hGi.eq] using hT.1.conjTranspose_mul_mul_same G⁻¹
  obtain ⟨E, hE⟩ := normalized_test_real hp.1 hT.1 hp.2 hT.2
  have hdreal (i j : I) : (D i j).im = 0 := by
    change (((CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹) i j).im = 0
    rw [hE]
    simp
  have hG : G.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hQ : (CFC.sqrt D).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hd := sqrt_det_unit_of_posDef hP
  change listGram e (rotateList (CFC.sqrt D) (covarianceColumn e P)) = T
  rw [listGram, listCoordinate_real_mix e _ _ (sqrt_is_real hD hdreal),
    listCoordinate_covarianceColumn e he ho hp]
  change G * CFC.sqrt D * (G * CFC.sqrt D)ᴴ = T
  rw [Matrix.conjTranspose_mul, hG.eq, hQ.eq]
  have hh : G * CFC.sqrt D * (CFC.sqrt D * G) = G * D * G := by
    rw [show G * CFC.sqrt D * (CFC.sqrt D * G) =
      G * ((CFC.sqrt D * CFC.sqrt D) * G) by simp only [Matrix.mul_assoc],
      CFC.sqrt_mul_sqrt_self D hD.nonneg, Matrix.mul_assoc G D G]
  rw [hh]
  calc
    _ = (G * G⁻¹) * T * (G⁻¹ * G) := by simp only [D, Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd,
      Matrix.one_mul, Matrix.mul_one]


/-- The union of a checked mixed input and its reflected adjoint. -/
def mixedTestFamily {J : Type*} (V : J → Matrix N N ℂ) : J ⊕ J → Matrix N N ℂ :=
  Sum.elim V (fun j => (V j)ᴴ)

omit [Fintype I] [DecidableEq I] in
theorem mixedTestFamily_real {J : Type*} [Fintype J]
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian) (V : J → Matrix N N ℂ) :
    listGram e (mixedTestFamily V) ∈ realCovariance I := by
  refine listGram_real e he _ (Equiv.sumComm J J) ?_
  rintro (j | j) <;> simp [mixedTestFamily]

set_option maxHeartbeats 650000 in
-- The mixed test connects the pre-check bound to an actual iterated list.
open scoped Classical in
theorem checked_mixedTest_feasible {Q A : Type*} [Fintype Q] [Fintype A] [Nonempty A]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (M : Q → A → Matrix N N ℂ)
    (hM : ∀ x, Comparison.IsPOVM (M x))
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (hnp : ∀ (u : N → ℂ), realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ f : Q → A, (∑ x, p x * realForm (M x (f x)) u u) ≤ 3 / 4)
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    {P T : Matrix I I ℂ} (hP : P.PosDef) (hpR : P ∈ realCovariance I)
    (hT : T ∈ testCovariances (stateProbe e (X * X)))
    (hcap : (X * X - covarianceMarginal e P).PosSemidef) :
    let D := (CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹
    let W := covarianceColumn e P
    let B := rotateList (CFC.sqrt D) W
    let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 100000)
    let V := checkedListPower p (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X)
      (fun z : I × I => B z.1 * R * W z.2) 90
    listGram e (mixedTestFamily V) ∈ testCovariances (stateProbe e (X * X)) := by
  let D := (CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹
  let W := covarianceColumn e P
  let B := rotateList (CFC.sqrt D) W
  let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 100000)
  let V := checkedListPower p (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X)
    (fun z : I × I => B z.1 * R * W z.2) 90
  have hρ : (X * X).PosDef := by
    simpa only [hX.isHermitian.eq] using Matrix.PosDef.conjTranspose_mul_self X hX.mulVec_injective
  have hW (i : I) : (W i).IsHermitian :=
    rotateList_hermitian _ (sqrt_is_real hpR.1 hpR.2) e he i
  have hh : listGram e B = T := mixed_covarianceColumn_gram e he ho hP hpR hT.1
  have hB : ListProbeBound (X * X) B 1 := by
    apply probe_bound_of_stateProbe e he hexp hρ B
    intro z
    rw [hh]
    exact hT.2 z
  have hWcap : (X * X - ∑ i, W i * W i).PosSemidef := by
    change (X * X - ∑ i, covarianceColumn e P i * covarianceColumn e P i).PosSemidef
    rw [covarianceColumn_marginal e hpR.1 hpR.2]
    exact hcap
  have hbefore := challenger_mixed_root_probe W hρ hW hWcap (s := 1 / 100000)
    (by norm_num) hB
  have hafter : ListProbeBound (X * X) V ((3 / 4 : ℝ) ^ 90 * ((1 / 100000 : ℝ) ^ 2)⁻¹) :=
    checkedListPower_probe p hp M (fun x => (hM x).1) (fun x => (hM x).2)
      hX hnp _ (by positivity) hbefore 90
  have hboth : ListProbeBound (X * X) (mixedTestFamily V)
      (2 * ((3 / 4 : ℝ) ^ 90 * ((1 / 100000 : ℝ) ^ 2)⁻¹)) := by
    rw [two_mul]
    exact listProbe_union hafter (listProbe_adjoint hafter)
  refine ⟨mixedTestFamily_real e he V, ?_⟩
  intro z
  exact (stateProbe_of_probe_bound e he hexp hρ.posSemidef _ (by positivity)
    hboth z).trans challenger_checked_probe_constant.le

end Papers.LowTotalDegree.RevisedTensor
