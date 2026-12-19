module

public import Papers.LowTotalDegree.RevisedTensor.CovarianceChoice
import Mathlib.Tactic

/-! Finite-dimensional compactness for the actual covariance constraints. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {I N J H : Type*} [Fintype I] [Fintype N]

/-- Every entry of a positive matrix is bounded by its trace. -/
theorem psd_entry_norm_le_trace {A : Matrix I I ℂ}
    (hA : A.PosSemidef) (i j : I) : ‖A i j‖ ≤ A.trace.re := by
  classical
  let G := CFC.sqrt A
  have hg : Gᴴ * G = A := by
    rw [show Gᴴ = G from (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self A
  have hd (k : I) : (A k k).re = ∑ r, ‖G r k‖ ^ 2 := by
    rw [← hg]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hnorm : ‖A i j‖ ≤ ∑ k, ‖G k i‖ * ‖G k j‖ := by
    rw [← hg, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
    rw [Matrix.conjTranspose_apply, norm_mul, norm_star]
  have hmid : (∑ k, ‖G k i‖ * ‖G k j‖) ≤ ((A i i).re + (A j j).re) / 2 := by
    rw [hd, hd, ← Finset.sum_add_distrib, Finset.sum_div]
    exact sum_le_sum fun k _ => by nlinarith [sq_nonneg (‖G k i‖ - ‖G k j‖)]
  have htr (k : I) : (A k k).re ≤ A.trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact single_le_sum (f := fun x => (A x x).re)
      (fun x _ => (Complex.nonneg_iff.mp (hA.diag_nonneg (i := x))).1) (mem_univ k)
  linarith [htr i, htr j]

omit [Fintype I] in
/-- Entrywise real positive matrices, the ambient cone for the two covariance domains. -/
def realCovariance (I : Type*) : Set (Matrix I I ℂ) :=
  {A | A.PosSemidef ∧ ∀ i j, (A i j).im = 0}

omit [Fintype I] in
theorem realCovariance_closed : IsClosed (realCovariance I) := by
  unfold realCovariance
  change IsClosed ({A : Matrix I I ℂ | A.PosSemidef} ∩
    {A : Matrix I I ℂ | ∀ i j, (A i j).im = 0})
  refine isClosed_setOfPred_posSemidef.inter ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (Complex.continuous_im.comp (continuous_apply_apply i j)) continuous_const

omit [Fintype I] in
theorem realCovariance_convex : Convex ℝ (realCovariance I) := by
  rintro A ⟨hA, hAr⟩ B ⟨hB, hBr⟩ a b ha hb _
  refine ⟨(hA.smul ha).add (hB.smul hb), fun i j => ?_⟩
  simp [Matrix.smul_apply, Complex.real_smul, Complex.mul_im, hAr, hBr]

/-- The real positive trace cap is compact, with no eigenvalue lower bound. -/
theorem realCovariance_trace_compact (c : ℝ) :
    IsCompact (realCovariance I ∩ {A : Matrix I I ℂ | A.trace.re ≤ c}) := by
  have hbox : IsCompact (Set.univ.pi fun _ : I =>
      Set.univ.pi fun _ : I => Metric.closedBall (0 : ℂ) c) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset
    (realCovariance_closed.inter
      (isClosed_le (Complex.continuous_re.comp continuous_id.matrix_trace) continuous_const)) ?_
  rintro A ⟨hA, htr⟩ i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (psd_entry_norm_le_trace hA.1 i j).trans htr

/-- The covariance for the maximizing list: real, PSD, state-capped marginal
and small defect. The defect is supplied as its linear functional. -/
def listCovariances (e : I → Matrix N N ℂ) (ρ : Matrix N N ℂ)
    (defect : Matrix I I ℂ →L[ℝ] ℝ) (s : ℝ) : Set (Matrix I I ℂ) :=
  {P | P ∈ realCovariance I ∧ (ρ - covarianceMarginal e P).PosSemidef ∧ defect P ≤ s ^ 2}

/-- The test domain: each normalized coefficient functional is bounded by one. -/
def testCovariances (test : J → Matrix I I ℂ →L[ℝ] ℝ) : Set (Matrix I I ℂ) :=
  {T | T ∈ realCovariance I ∧ ∀ j, test j T ≤ 1}

theorem listCovariances_closed (e : I → Matrix N N ℂ) (ρ : Matrix N N ℂ)
    (defect : Matrix I I ℂ →L[ℝ] ℝ) (s : ℝ) : IsClosed (listCovariances e ρ defect s) := by
  change IsClosed (realCovariance I ∩ ({P | (ρ - covarianceMarginal e P).PosSemidef} ∩
    {P | defect P ≤ s ^ 2}))
  refine realCovariance_closed.inter (IsClosed.inter ?_
    (isClosed_le defect.continuous continuous_const))
  exact isClosed_setOfPred_posSemidef.preimage
    (continuous_const.sub (continuous_covarianceMarginal e))

omit [Fintype I] in
theorem testCovariances_closed (test : J → Matrix I I ℂ →L[ℝ] ℝ) :
    IsClosed (testCovariances test) := by
  change IsClosed (realCovariance I ∩ {A : Matrix I I ℂ | ∀ j, test j A ≤ 1})
  refine realCovariance_closed.inter ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le (test j).continuous continuous_const

theorem listCovariances_convex (e : I → Matrix N N ℂ) (ρ : Matrix N N ℂ)
    (defect : Matrix I I ℂ →L[ℝ] ℝ) (s : ℝ) : Convex ℝ (listCovariances e ρ defect s) := by
  rintro P ⟨hP, hPc, hPd⟩ Q ⟨hQ, hQc, hQd⟩ a b ha hb hab
  refine ⟨realCovariance_convex hP hQ ha hb hab, ?_, ?_⟩
  · have h₁ := (hPc.smul ha).add (hQc.smul hb)
    rw [covarianceMarginal_mix]
    have he : ρ - ((a : ℂ) • covarianceMarginal e P + (b : ℂ) • covarianceMarginal e Q) =
        a • (ρ - covarianceMarginal e P) + b • (ρ - covarianceMarginal e Q) := by
      have hρ : (a + b) • ρ = ρ := by rw [hab, one_smul]
      rw [add_smul] at hρ
      rw [← cov_real_smul, ← cov_real_smul]
      rw [smul_sub, smul_sub]
      nth_rw 1 [← hρ]
      abel
    exact he.symm ▸ h₁
  · simp only [map_add, map_smul, smul_eq_mul]
    calc
      _ ≤ a * s ^ 2 + b * s ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hPd ha) (mul_le_mul_of_nonneg_left hQd hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

omit [Fintype I] in
theorem testCovariances_convex (test : J → Matrix I I ℂ →L[ℝ] ℝ) :
    Convex ℝ (testCovariances test) := by
  rintro P ⟨hP, hp⟩ Q ⟨hQ, hq⟩ a b ha hb hab
  refine ⟨realCovariance_convex hP hQ ha hb hab, fun j => ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hp j) ha, mul_le_mul_of_nonneg_left (hq j) hb]

/-- The state-capped list domain is compact in an orthonormal Hermitian basis. -/
theorem listCovariances_compact [DecidableEq I]
    (e : I → Matrix N N ℂ) (ρ : Matrix N N ℂ)
    (horth : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    (defect : Matrix I I ℂ →L[ℝ] ℝ) (s : ℝ) :
    IsCompact (listCovariances e ρ defect s) := by
  have hmass (P : Matrix I I ℂ) : (covarianceMarginal e P).trace = P.trace := by
    simp only [covarianceMarginal, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  refine (realCovariance_trace_compact ρ.trace.re).of_isClosed_subset
    (listCovariances_closed e ρ defect s) ?_
  rintro P ⟨hP, hc, _⟩
  refine ⟨hP, ?_⟩
  change P.trace.re ≤ ρ.trace.re
  have h := (Complex.nonneg_iff.mp hc.trace_nonneg).1
  simpa only [Matrix.trace_sub, hmass, Complex.sub_re, sub_nonneg] using h

/-- It suffices to find finitely many test functionals that sum to the trace.
The constraints may still range over an infinite family of unit test vectors. -/
theorem testCovariances_compact [Fintype H]
    (test : J → Matrix I I ℂ →L[ℝ] ℝ) (j : H → J)
    (hcover : ∀ T ∈ testCovariances test, T.trace.re ≤ ∑ i, test (j i) T) :
    IsCompact (testCovariances test) := by
  refine (realCovariance_trace_compact (Fintype.card H)).of_isClosed_subset
    (testCovariances_closed test) ?_
  intro T hT
  refine ⟨hT.1, (hcover T hT).trans ?_⟩
  calc
    _ ≤ ∑ _ : H, (1 : ℝ) := Finset.sum_le_sum fun i _ => hT.2 (j i)
    _ = _ := by simp

/-- The PSD part of the marginal condition is automatic for a real covariance. -/
theorem covarianceMarginal_psd
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    {P : Matrix I I ℂ} (hP : P ∈ realCovariance I) :
    (covarianceMarginal e P).PosSemidef := by
  classical
  rw [← covarianceColumn_marginal e hP.1 hP.2]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  have hw := rotateList_hermitian _ (sqrt_is_real hP.1 hP.2) e he i
  change (covarianceColumn e P i)ᴴ = covarianceColumn e P i at hw
  simpa only [hw] using Matrix.posSemidef_conjTranspose_mul_self (covarianceColumn e P i)

/-- Apply joint minimax to the displayed list and test constraints. -/
theorem covariance_choice_on_constraints [DecidableEq I] [DecidableEq N] [Fintype H]
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (horth : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    {X : Matrix N N ℂ} (hX : X.PosDef) (hn : (X * X).trace.re = 1)
    (defect : Matrix I I ℂ →L[ℝ] ℝ) (test : J → Matrix I I ℂ →L[ℝ] ℝ) (j : H → J)
    (hcover : ∀ T ∈ testCovariances test, T.trace.re ≤ ∑ i, test (j i) T)
    {p₀ : Matrix I I ℂ × Matrix I I ℂ} {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (h₀ : p₀ ∈ (listCovariances e (X * X) defect s).prod (testCovariances test))
    (hp₀ : p₀.1.PosDef ∧ p₀.2.PosDef) :
    let D := (listCovariances e (X * X) defect s).prod (testCovariances test)
    ∃ p ∈ regularizedDomain D p₀ (s ^ 2),
      p.1.PosDef ∧ p.2.PosDef ∧
        ∀ q ∈ D, -2 * s ≤ covarianceObjective e X⁻¹ s q p := by
  dsimp only
  refine covariance_choice_regularized e he hX hn
    ((listCovariances_compact e _ horth defect s).prod (testCovariances_compact test j hcover))
    ((listCovariances_convex e _ defect s).prod (testCovariances_convex test))
    ?_ h₀ hp₀ hs hs'
  rintro p ⟨⟨hP, hcap, _⟩, hT, _⟩
  exact ⟨hP.1, hT.1, hP.2, hT.2, covarianceMarginal_psd e he hP, hcap⟩

/-- Real-linear evaluation of the covariance on one complex coefficient vector. -/
noncomputable def coefficientProbe (v : I → ℂ) : Matrix I I ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => realForm A v v
      map_add' := fun A B => by
        simp only [realForm, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      map_smul' := fun c A => by
        rw [cov_real_smul c A]
        simp only [realForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rfl }

lemma coefficientProbe_apply (v : I → ℂ) (A : Matrix I I ℂ) :
    coefficientProbe v A = realForm A v v := rfl

/-- If the finite set of coefficient vectors resolves the identity, their probes
sum to the trace of every covariance, without any positivity requirement. -/
theorem coefficientProbe_trace_sum [Fintype H] [DecidableEq I]
    (v : H → I → ℂ) (hv : ∀ i j, (∑ k, star (v k i) * v k j) = if i = j then 1 else 0)
    (A : Matrix I I ℂ) :
    (∑ k, coefficientProbe (v k) A) = A.trace.re := by
  simp only [coefficientProbe_apply, realForm, dotProduct, Matrix.mulVec, Pi.star_apply,
    ← Complex.re_sum, Finset.mul_sum]
  congr 1
  calc
    _ = ∑ i, ∑ j, ∑ k, A i j * (star (v k i) * v k j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rfl

/-- The two specific reference covariances of the weighted proof. The hypotheses here
are the scalar inequalities obtained from Parseval and the state's minimum eigenvalue. -/
theorem reference_covariances [DecidableEq I]
    (e : I → Matrix N N ℂ) (ρ : Matrix N N ℂ)
    (defect : Matrix I I ℂ →L[ℝ] ℝ) (test : J → Matrix I I ℂ →L[ℝ] ℝ)
    {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (hcap : (ρ - (s ^ 2 * lam ^ 2) • covarianceMarginal e 1).PosSemidef)
    (hdef : lam ^ 2 * defect 1 ≤ 1) (htest : ∀ j, lam ^ 2 * test j 1 ≤ 1) :
    let P₀ : Matrix I I ℂ := (s ^ 2 * lam ^ 2) • 1
    let T₀ : Matrix I I ℂ := lam ^ 2 • 1
    (P₀, T₀) ∈ (listCovariances e ρ defect s).prod (testCovariances test) ∧
      P₀.PosDef ∧ T₀.PosDef := by
  dsimp only
  have ha : 0 < s ^ 2 * lam ^ 2 := mul_pos (pow_pos hs _) (pow_pos hlam _)
  have hb : 0 < lam ^ 2 := pow_pos hlam _
  have hr (r : ℝ) : ∀ i j, ((r • (1 : Matrix I I ℂ)) i j).im = 0 := by
    intro i j
    by_cases h : i = j <;> simp [Matrix.smul_apply, h, Complex.real_smul]
  have hP := (Matrix.PosDef.one (n := I) (R := ℂ)).smul ha
  have hT := (Matrix.PosDef.one (n := I) (R := ℂ)).smul hb
  refine ⟨⟨⟨⟨hP.posSemidef, hr _⟩, ?_, ?_⟩, ⟨hT.posSemidef, hr _⟩, ?_⟩, hP, hT⟩
  · have h := covarianceMarginal_mix e (1 : Matrix I I ℂ) 0 (s ^ 2 * lam ^ 2) 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h
    rw [h, ← cov_real_smul]
    exact hcap
  · simp only [map_smul, smul_eq_mul]
    calc
      _ = s ^ 2 * (lam ^ 2 * defect 1) := by ring
      _ ≤ s ^ 2 * 1 := mul_le_mul_of_nonneg_left hdef (sq_nonneg s)
      _ = _ := mul_one _
  · intro j
    simpa only [map_smul, smul_eq_mul] using htest j

/-- A resolving subfamily certifies compactness of the unit-coefficient constraints. -/
theorem coefficientTest_compact [DecidableEq I] [Fintype H]
    (v : J → I → ℂ) (j : H → J)
    (hv : ∀ a b, (∑ k, star (v (j k) a) * v (j k) b) = if a = b then 1 else 0) :
    IsCompact (testCovariances (fun k => coefficientProbe (v k))) :=
  testCovariances_compact _ j fun T _ =>
    (coefficientProbe_trace_sum (v ∘ j) hv T).ge

/-- The unscaled identity test value is exactly the squared coefficient norm. -/
theorem coefficientProbe_one [DecidableEq I] (v : I → ℂ) :
    coefficientProbe v 1 = ∑ i, Complex.normSq (v i) := by
  simp only [coefficientProbe_apply, realForm, Matrix.one_mulVec, dotProduct, Pi.star_apply,
    Complex.star_def, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- The singleton challenger whose marginal equals the state forces the selected
pair to retain mass. Its own covariance is allowed to have rank one. -/
theorem covariance_mass_of_singleton [DecidableEq I] [DecidableEq N]
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (hn : (X * X).trace.re = 1)
    {Y P T : Matrix I I ℂ} (hY : Y ∈ realCovariance I)
    (hP : P.PosDef) (hT : T.PosDef) (hp : ∀ i j, (P i j).im = 0)
    (hcap : (X * X - covarianceMarginal e P).PosSemidef)
    (hA : covarianceMarginal e Y = X * X)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4)
    (hobj : -2 * s ≤ covarianceObjective e X⁻¹ s (Y, 0) (P, T)) :
    1 - s ≤ covMass e P := by
  have hK := hX.posSemidef.inv.isHermitian
  have hu := (weightedScore_covariance_upper e he hY.1 Matrix.PosSemidef.zero
    hP hT hY.2 hp X⁻¹ hK).2
  have hdet := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hG : X⁻¹ * (X * X) * X⁻¹ = 1 := by
    rw [← Matrix.mul_assoc X⁻¹ X X, Matrix.nonsing_inv_mul X hdet, one_mul,
      Matrix.mul_nonsing_inv X hdet]
  rw [hA, hG, one_mul] at hu
  have hb := (Complex.nonneg_iff.mp hcap.trace_nonneg).1
  simp only [Matrix.trace_sub, Complex.sub_re, hn] at hb
  apply selected_mass hs hs' (sub_nonneg.mp hb)
  simp only [covarianceObjective, covMass, covGram, hA, hn, hG, one_mul] at hobj ⊢
  linarith only [hu, hobj]

end Papers.LowTotalDegree.RevisedTensor
