module

public import Papers.LowTotalDegree.RevisedTensor.Covariance
public import Papers.LowTotalDegree.RevisedTensor.RegularizedDomain
public import Papers.LowTotalDegree.RevisedTensor.Scalar
import Mathlib.Tactic

/-! The actual covariance objective in the joint regularized minimax. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

variable {I O N : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype N] [DecidableEq N]

lemma continuous_matrix_inverse_pd {E : Type*} [TopologicalSpace E]
    {A : E → Matrix I I ℂ} (hc : Continuous A) (hp : ∀ x, (A x).PosDef) :
    Continuous (fun x => (A x)⁻¹) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine (continuousAt_matrix_inv _ ?_).comp hc.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (hp x).isUnit).ne_zero

omit [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] in
lemma continuous_jointIndex {E : Type*} [TopologicalSpace E]
    {A B : E → Matrix I I ℂ} (ha : Continuous A) (hb : Continuous B)
    [DecidableEq O] :
    Continuous (fun x => jointIndex (O := O) (A x) (B x)) := by
  refine continuous_matrix fun i j => ?_
  change Continuous (fun x =>
    A x i.1 j.1 * (B x i.2.1 j.2.1 * (1 : Matrix O O ℂ) i.2.2 j.2.2))
  exact (ha.matrix_elem _ _).mul ((hb.matrix_elem _ _).mul continuous_const)

theorem continuous_weightedScore_internal {E : Type*} [TopologicalSpace E]
    (μ : I × (I × O) → ℂ) {Y S P T : E → Matrix I I ℂ}
    (hY : Continuous Y) (hS : Continuous S) (hP : Continuous P) (hT : Continuous T)
    (hy : ∀ x, (Y x).PosDef) (hs : ∀ x, (S x).PosDef)
    (hp : ∀ x, (P x).PosDef) (ht : ∀ x, (T x).PosDef) :
    Continuous (fun x => weightedScore μ (Y x) (S x) (P x) (T x)) := by
  simp_rw [weightedScore_eq_inverse μ (hy _) (hs _) (hp _) (ht _)]
  have ha : Continuous (fun x => scoreCoeff (O := O) (Y x) (S x) (P x) (T x)) :=
    (continuous_jointIndex hY (continuous_matrix_inverse_pd hP hp)).add
      (continuous_jointIndex hS (continuous_matrix_inverse_pd hT ht))
  have hb : Continuous (fun x => firstIndex (O := O) (Y x)) := by
    refine continuous_matrix fun i j => ?_
    change Continuous (fun x => Y x i.1 j.1 * (1 : Matrix (I × O) (I × O) ℂ) i.2 j.2)
    exact (hY.matrix_elem _ _).mul continuous_const
  exact continuous_inverseForm ha (hb.matrix_mulVec continuous_const)
    (fun x => scoreCoeff_pd (hy x) (hs x) (hp x) (ht x))

omit [DecidableEq I] [DecidableEq N] in
lemma continuous_covarianceMarginal (e : I → Matrix N N ℂ) :
    Continuous (covarianceMarginal e) := by
  unfold covarianceMarginal
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_apply_apply i j).smul continuous_const

omit [DecidableEq I] [DecidableEq N] in
lemma covarianceMarginal_mix (e : I → Matrix N N ℂ) (Y P : Matrix I I ℂ) (a b : ℝ) :
    covarianceMarginal e (a • Y + b • P) =
      (a : ℂ) • covarianceMarginal e Y + (b : ℂ) • covarianceMarginal e P := by
  simp only [covarianceMarginal, Matrix.add_apply, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ),
    add_smul, smul_smul, smul_eq_mul, Finset.sum_add_distrib, Finset.smul_sum]
  rfl

omit [DecidableEq I] [DecidableEq N] in
noncomputable def covMass (e : I → Matrix N N ℂ) (P : Matrix I I ℂ) : ℝ :=
  (covarianceMarginal e P).trace.re

omit [DecidableEq I] [DecidableEq N] in
noncomputable def covGram (e : I → Matrix N N ℂ) (K : Matrix N N ℂ)
    (Y P : Matrix I I ℂ) : ℝ :=
  (K * covarianceMarginal e Y * K * covarianceMarginal e P).trace.re

omit [DecidableEq I] [DecidableEq N] in
lemma covMass_mix (e : I → Matrix N N ℂ) (Y P : Matrix I I ℂ) (a b : ℝ) :
    covMass e (a • Y + b • P) = a * covMass e Y + b * covMass e P := by
  simp [covMass, covarianceMarginal_mix, Complex.mul_re]

omit [DecidableEq I] [DecidableEq N] in
lemma covGram_mix_left (e : I → Matrix N N ℂ) (K : Matrix N N ℂ)
    (Y Y' P : Matrix I I ℂ) (a b : ℝ) :
    covGram e K (a • Y + b • Y') P = a * covGram e K Y P + b * covGram e K Y' P := by
  simp [covGram, covarianceMarginal_mix, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_smul, Complex.mul_re]

omit [DecidableEq I] [DecidableEq N] in
lemma covGram_mix_right (e : I → Matrix N N ℂ) (K : Matrix N N ℂ)
    (Y P P' : Matrix I I ℂ) (a b : ℝ) :
    covGram e K Y (a • P + b • P') = a * covGram e K Y P + b * covGram e K Y P' := by
  simp [covGram, covarianceMarginal_mix, Matrix.mul_add, Matrix.mul_smul,
    Complex.mul_re]

/-- The joint score in (M10), including the diagonal benchmark and mass reward. -/
noncomputable def covarianceObjective (e : I → Matrix N N ℂ) (K : Matrix N N ℂ)
    (s : ℝ) (q p : Matrix I I ℂ × Matrix I I ℂ) : ℝ :=
  let μ : I × (I × (N × N)) → ℂ := fun x =>
    pairProduct e K x.1 x.2.1 x.2.2.1 x.2.2.2
  weightedScore μ q.1 q.2 p.1 p.2 - covGram e K q.1 p.1 / 2 +
    s⁻¹ * (covMass e p.1 - covMass e q.1)

omit [DecidableEq I] [DecidableEq N] in
lemma continuous_covMass (e : I → Matrix N N ℂ) : Continuous (covMass e) :=
  Complex.continuous_re.comp (continuous_covarianceMarginal e).matrix_trace

omit [DecidableEq I] [DecidableEq N] in
lemma continuous_covGram {E : Type*} [TopologicalSpace E]
    (e : I → Matrix N N ℂ) (K : Matrix N N ℂ) {Y P : E → Matrix I I ℂ}
    (hY : Continuous Y) (hP : Continuous P) :
    Continuous (fun x => covGram e K (Y x) (P x)) :=
  Complex.continuous_re.comp (((continuous_const.matrix_mul
    ((continuous_covarianceMarginal e).comp hY)).matrix_mul continuous_const).matrix_mul
      ((continuous_covarianceMarginal e).comp hP)).matrix_trace

theorem continuous_covarianceObjective {E : Type*} [TopologicalSpace E]
    (e : I → Matrix N N ℂ) (K : Matrix N N ℂ) (s : ℝ)
    {q p : E → Matrix I I ℂ × Matrix I I ℂ}
    (hq : Continuous q) (hp : Continuous p)
    (hqpd : ∀ x, (q x).1.PosDef ∧ (q x).2.PosDef)
    (hppd : ∀ x, (p x).1.PosDef ∧ (p x).2.PosDef) :
    Continuous (fun x => covarianceObjective e K s (q x) (p x)) := by
  unfold covarianceObjective
  exact ((continuous_weightedScore_internal _ hq.fst hq.snd hp.fst hp.snd
    (fun x => (hqpd x).1) (fun x => (hqpd x).2)
    (fun x => (hppd x).1) (fun x => (hppd x).2)).sub
      ((continuous_covGram e K hq.fst hp.fst).div_const 2)).add
      (continuous_const.mul (((continuous_covMass e).comp hp.fst).sub
        ((continuous_covMass e).comp hq.fst)))

omit [Fintype I] [DecidableEq I] in
lemma cov_real_smul (a : ℝ) (A : Matrix I I ℂ) : a • A = (a : ℂ) • A := by
  ext i j
  exact Complex.real_smul

lemma covarianceObjective_convex (e : I → Matrix N N ℂ) (K : Matrix N N ℂ) (s : ℝ)
    {D : Set (Matrix I I ℂ × Matrix I I ℂ)} (hcv : Convex ℝ D)
    (hD : ∀ q ∈ D, q.1.PosSemidef ∧ q.2.PosSemidef)
    {p : Matrix I I ℂ × Matrix I I ℂ} (hp : p.1.PosDef ∧ p.2.PosDef) :
    ConvexOn ℝ D (fun q => covarianceObjective e K s q p) := by
  refine ⟨hcv, ?_⟩
  intro q hq r hr a b ha hb hab
  let μ : I × (I × (N × N)) → ℂ := fun x =>
    pairProduct e K x.1 x.2.1 x.2.2.1 x.2.2.2
  have h := weightedScore_mix_challenger μ
    (hD q hq).1 (hD q hq).2 (hD r hr).1 (hD r hr).2 hp.1 hp.2 ha hb
  rw [← cov_real_smul, ← cov_real_smul, ← cov_real_smul, ← cov_real_smul] at h
  change weightedScore μ (a • q.1 + b • r.1) (a • q.2 + b • r.2) p.1 p.2 -
      covGram e K (a • q.1 + b • r.1) p.1 / 2 +
      s⁻¹ * (covMass e p.1 - covMass e (a • q.1 + b • r.1)) ≤
    a * (weightedScore μ q.1 q.2 p.1 p.2 - covGram e K q.1 p.1 / 2 +
      s⁻¹ * (covMass e p.1 - covMass e q.1)) +
    b * (weightedScore μ r.1 r.2 p.1 p.2 - covGram e K r.1 p.1 / 2 +
      s⁻¹ * (covMass e p.1 - covMass e r.1))
  rw [covGram_mix_left, covMass_mix]
  nlinarith only [h, congrArg (fun t => t * covMass e p.1 * s⁻¹) hab]

lemma covarianceObjective_concave (e : I → Matrix N N ℂ) (K : Matrix N N ℂ) (s : ℝ)
    {D : Set (Matrix I I ℂ × Matrix I I ℂ)} (hcv : Convex ℝ D)
    (hD : ∀ p ∈ D, p.1.PosDef ∧ p.2.PosDef)
    {q : Matrix I I ℂ × Matrix I I ℂ} (hq : q.1.PosDef ∧ q.2.PosDef) :
    ConcaveOn ℝ D (covarianceObjective e K s q) := by
  refine ⟨hcv, ?_⟩
  intro p hp r hr a b ha hb hab
  have hm := hD _ (hcv hp hr ha hb hab)
  change (a • p.1 + b • r.1).PosDef ∧ (a • p.2 + b • r.2).PosDef at hm
  let μ : I × (I × (N × N)) → ℂ := fun x =>
    pairProduct e K x.1 x.2.1 x.2.2.1 x.2.2.2
  have h := weightedScore_mix_maximizer μ
    hq.1 hq.2 (hD p hp).1 (hD p hp).2 (hD r hr).1 (hD r hr).2 ha hb
    (by simpa only [cov_real_smul] using hm.1)
    (by simpa only [cov_real_smul] using hm.2)
  rw [← cov_real_smul, ← cov_real_smul, ← cov_real_smul, ← cov_real_smul] at h
  change a * (weightedScore μ q.1 q.2 p.1 p.2 - covGram e K q.1 p.1 / 2 +
      s⁻¹ * (covMass e p.1 - covMass e q.1)) +
    b * (weightedScore μ q.1 q.2 r.1 r.2 - covGram e K q.1 r.1 / 2 +
      s⁻¹ * (covMass e r.1 - covMass e q.1)) ≤
    weightedScore μ q.1 q.2 (a • p.1 + b • r.1) (a • p.2 + b • r.2) -
      covGram e K q.1 (a • p.1 + b • r.1) / 2 +
      s⁻¹ * (covMass e (a • p.1 + b • r.1) - covMass e q.1)
  rw [covGram_mix_right, covMass_mix]
  nlinarith only [h, congrArg (fun t => t * covMass e q.1 * s⁻¹) hab]

/-- Select a positive-definite pair against every challenger in a compact convex
feasible covariance domain. The challenger may lie on the singular boundary. -/
theorem covariance_choice_regularized (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (hn : (X * X).trace.re = 1)
    {D : Set (Matrix I I ℂ × Matrix I I ℂ)} (hc : IsCompact D) (hcv : Convex ℝ D)
    (hD : ∀ p ∈ D, p.1.PosSemidef ∧ p.2.PosSemidef ∧
      (∀ i j, (p.1 i j).im = 0) ∧ (∀ i j, (p.2 i j).im = 0) ∧
      (covarianceMarginal e p.1).PosSemidef ∧ (X * X - covarianceMarginal e p.1).PosSemidef)
    {p₀ : Matrix I I ℂ × Matrix I I ℂ} (h₀ : p₀ ∈ D)
    (hp₀ : p₀.1.PosDef ∧ p₀.2.PosDef) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    ∃ p ∈ regularizedDomain D p₀ (s ^ 2),
      p.1.PosDef ∧ p.2.PosDef ∧
        ∀ q ∈ D, -2 * s ≤ covarianceObjective e X⁻¹ s q p := by
  let R := regularizedDomain D p₀ (s ^ 2)
  have hη : 0 < s ^ 2 := pow_pos hs _
  have hη' : s ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs')]
  have hsub : R ⊆ D := by
    rintro _ ⟨q, hq, rfl⟩
    exact hcv hq h₀ (sub_nonneg.mpr hη') hη.le (sub_add_cancel _ _)
  have hpd : ∀ q ∈ R, q.1.PosDef ∧ q.2.PosDef := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨regularized_matrix_pd (hD q hq).1 hp₀.1 hη hη',
      regularized_matrix_pd (hD q hq).2.1 hp₀.2 hη hη'⟩
  have hne : R.Nonempty := ⟨_, ⟨p₀, h₀, rfl⟩⟩
  have hrcv := regularizedDomain_convex hcv p₀ (s ^ 2)
  have hrc := regularizedDomain_compact hc p₀ (s ^ 2)
  let f := covarianceObjective e X⁻¹ s
  have hK := hX.posSemidef.inv.isHermitian
  have hdiag (p) (hp : p ∈ R) : f p p = 0 := by
    have h := hD p (hsub hp)
    simp only [f, covarianceObjective, covGram, weightedScore_covariance_self_trace e he
      (hpd p hp).1 (hpd p hp).2 h.2.2.1 h.2.2.2.1 X⁻¹ hK, sub_self, mul_zero, add_zero]
  have hcontq (p) (hp : p ∈ R) : ContinuousOn (fun q => f q p) R := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_covarianceObjective e X⁻¹ s continuous_subtype_val continuous_const
      (fun q : R => hpd q q.property) (fun _ : R => hpd p hp)
  have hcontp (q) (hq : q ∈ R) : ContinuousOn (f q) R := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_covarianceObjective e X⁻¹ s continuous_const continuous_subtype_val
      (fun _ : R => hpd q hq) (fun p : R => hpd p p.property)
  obtain ⟨p, hp, hbound⟩ := select_regularized_pair hne hrcv hrc f hdiag hcontq hcontp
    (fun p hp => covarianceObjective_convex e X⁻¹ s hrcv
      (fun q hq => ⟨(hpd q hq).1.posSemidef, (hpd q hq).2.posSemidef⟩) (hpd p hp))
    (fun q hq => covarianceObjective_concave e X⁻¹ s hrcv hpd (hpd q hq))
  refine ⟨p, hp, (hpd p hp).1, (hpd p hp).2, fun q hq => ?_⟩
  have hcvq := covarianceObjective_convex e X⁻¹ s hcv
    (fun r hr => ⟨(hD r hr).1, (hD r hr).2.1⟩) (hpd p hp)
  have hd₀ := hD p₀ h₀
  have hdp := hD p (hsub hp)
  have hgram := covariance_trace_bounds hX hn hd₀.2.2.2.2.1 hdp.2.2.2.2.1
    hd₀.2.2.2.2.2 hdp.2.2.2.2.2
  have hmass₀ := (Complex.nonneg_iff.mp hd₀.2.2.2.2.1.trace_nonneg).1
  have hmassp := (Complex.nonneg_iff.mp hdp.2.2.2.2.2.trace_nonneg).1
  simp only [Matrix.trace_sub, Complex.sub_re, hn] at hmassp
  have hu := (weightedScore_covariance_upper e he hd₀.1 hd₀.2.1
    (hpd p hp).1 (hpd p hp).2 hd₀.2.2.1 hdp.2.2.1 X⁻¹ hK).2
  have h₀bound : f p₀ p ≤ 1 + s⁻¹ := by
    simp only [f, covarianceObjective, covGram, covMass]
    nlinarith only [hu, hgram.1, hgram.2, hmass₀, hmassp,
      mul_nonneg (inv_nonneg.mpr hs.le) hmass₀,
      mul_nonneg (inv_nonneg.mpr hs.le) hmassp]
  exact extend_challenger hcvq hq h₀ hs hs' h₀bound (hbound _ ⟨q, hq, rfl⟩)

end Papers.LowTotalDegree.RevisedTensor
