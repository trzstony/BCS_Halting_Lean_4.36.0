module

public import Papers.LowTotalDegree.BCSHalting.SharpCheckIteration
public import Papers.LowTotalDegree.BCSHalting.ProbeContraction
public import Papers.LowTotalDegree.RevisedTensor.ChallengerMix
import Mathlib.Tactic

/-! Assemble the actual pair of challengers from the manuscript's settings,
not the weaker numerical parameters of the previous proof. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting
open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N I : Type*} [Fintype N] [Fintype I]

set_option maxHeartbeats 650000 in
-- Transfer the three initial bounds to the actual pair-indexed list.
open scoped Classical in
theorem checkedChallenger_one_sixty {Q A S G : Type*}
    [Fintype Q] [Fintype A] [Fintype S] [Fintype G]
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (W : I → Matrix N N ℂ) (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hc : (X * X - ∑ i, W i * W i).PosSemidef)
    (hδ : blockDefect law.point M X ≤ (1 / 4096 : ℝ) ^ 8)
    (hd : (∑ i, blockDefect law.point M (W i)) ≤ (1 / 4096 : ℝ) ^ 2) :
    let A₀ := ∑ i, W i * W i
    let R := challengerRoot A₀ (X * X) (1 / 4096)
    let U := checkedListPower law.point
      (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X)
      (fun j : I × I => challengerPair W R j.1 j.2) 160
    (∑ j, blockDefect law.point M (U j)) < (1 / 4096 : ℝ) ^ 2 ∧
      (A₀.trace.re - 26 * (1 / 4096 : ℝ) ^ 2 ≤ ∑ j, rectSquare (U j)) ∧
      (∑ k ∈ range 160, ∑ i, blockDefect law.point M
        (checkedListPower law.point (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X)
          (fun j : I × I => challengerPair W R j.1 j.2) k i)) ≤
        13 * (1 / 4096 : ℝ) ^ 2 := by
  classical
  let K x a := CFC.sqrt (M x a)
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hbd := challengerPair_bounds W hW hX ht hc (s := 1 / 4096) (by norm_num)
  have hh := challengerPair_defect law.point law.point_nonneg law.point_total M K
    hK hsq (fun x => (hM x).2) W hW hX (s := 1 / 4096) (by norm_num)
  let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 4096)
  let Z (j : I × I) := challengerPair W R j.1 j.2
  have h := checkedListPower_one_sixty law f B hB hcoll M hM havg Z hX ht
    ?_ ?_ hδ ?_ (∑ i, W i * W i).trace.re ?_
  · exact ⟨h.1, h.2.2, h.2.1⟩
  · simpa only [Fintype.sum_prod_type] using hbd.1
  · simpa only [Fintype.sum_prod_type] using hbd.2.1
  · simp only [Fintype.sum_prod_type]
    refine hh.trans ?_
    have hδ' := mul_le_mul_of_nonneg_left hδ (sq_nonneg (1 / 4096 : ℝ))
    linarith only [hd, hδ']
  · simpa only [Fintype.sum_prod_type] using hbd.2.2


set_option maxHeartbeats 650000 in
-- Identify the three list statistics with those of the Gram on the faithful support.
open scoped Classical in
theorem sharpChallenger_feasible {Q A S G : Type*}
    [Fintype Q] [Fintype A] [Fintype S] [Fintype G]
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (e W : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hc : (X * X - ∑ i, W i * W i).PosSemidef)
    (hδ : blockDefect law.point M X ≤ (1 / 4096 : ℝ) ^ 8)
    (hd : (∑ i, blockDefect law.point M (W i)) ≤ (1 / 4096 : ℝ) ^ 2) :
    let A₀ := ∑ i, W i * W i
    let R := challengerRoot A₀ (X * X) (1 / 4096)
    let U := checkedListPower law.point
      (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X)
      (fun j : I × I => challengerPair W R j.1 j.2) 160
    let Y := listGram e U
    Y ∈ listCovariances e (X * X) (blockCovarianceDefect e law.point M) (1 / 4096) ∧
      A₀.trace.re - 26 * (1 / 4096 : ℝ) ^ 2 ≤ Y.trace.re := by
  classical
  let A₀ := ∑ i, W i * W i
  let R := challengerRoot A₀ (X * X) (1 / 4096)
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let Z (j : I × I) := challengerPair W R j.1 j.2
  let U := checkedListPower law.point L Z 160
  let Y := listGram e U
  have hbd := challengerPair_bounds W hW hX ht hc (s := 1 / 4096) (by norm_num)
  have hl : (X * X - ∑ j, Z j * (Z j)ᴴ).PosSemidef := by
    simpa only [Fintype.sum_prod_type, Z] using hbd.1
  have hr : (X * X - ∑ j, (Z j)ᴴ * Z j).PosSemidef := by
    simpa only [Fintype.sum_prod_type, Z] using hbd.2.1
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by
    simp only [K, CFC.sqrt_mul_sqrt_self _ ((hM x).1 _).nonneg, (hM x).2]
  have hm := checkedListPower_marginals law.point law.point_nonneg law.point_total K hK hK1
    hX Z hl hr 160
  have h90 := checkedChallenger_one_sixty law f B hB hcoll M hM havg W hW hX ht hc hδ hd
  have hR : R.IsHermitian := (challengerRoot_psd A₀ (X * X) (1 / 4096)).isHermitian
  change Y ∈ listCovariances e (X * X) _ _ ∧ _ ≤ Y.trace.re
  refine ⟨⟨checkedPairGram_real e he law.point L W hW hR 160, ?_, ?_⟩, ?_⟩
  · simp only [Y, listGram_marginal e he hexp]
    exact hm.2
  · simp only [Y, listGram_defect law.point M e he hexp]
    exact h90.1.le
  · simp only [Y, listGram_mass e he hexp]
    exact h90.2.1



variable [DecidableEq I]

set_option maxHeartbeats 650000 in
-- The mixed test connects the pre-check bound to an actual iterated list.
open scoped Classical in
theorem sharp_mixedTest_feasible {Q A : Type*} [Fintype Q] [Fintype A] [Nonempty A]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (M : Q → A → Matrix N N ℂ)
    (hM : ∀ x, Comparison.IsPOVM (M x))
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (hnp : ∀ (u : N → ℂ), realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ f : Q → A, (∑ x, p x * realForm (M x (f x)) u u) ≤ 7 / 8)
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    {P T : Matrix I I ℂ} (hP : P.PosDef) (hpR : P ∈ realCovariance I)
    (hT : T ∈ testCovariances (stateProbe e (X * X)))
    (hcap : (X * X - covarianceMarginal e P).PosSemidef) :
    let D := (CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹
    let W := covarianceColumn e P
    let B := rotateList (CFC.sqrt D) W
    let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 4096)
    let V := checkedListPower p (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X)
      (fun z : I × I => B z.1 * R * W z.2) 160
    listGram e (mixedTestFamily V) ∈ testCovariances (stateProbe e (X * X)) := by
  let D := (CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹
  let W := covarianceColumn e P
  let B := rotateList (CFC.sqrt D) W
  let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 4096)
  let V := checkedListPower p (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X)
    (fun z : I × I => B z.1 * R * W z.2) 160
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
  have hbefore := challenger_mixed_root_probe W hρ hW hWcap (s := 1 / 4096)
    (by norm_num) hB
  have hafter : ListProbeBound (X * X) V ((7 / 8 : ℝ) ^ 160 * ((1 / 4096 : ℝ) ^ 2)⁻¹) :=
    checkedListPower_probe_at (7 / 8) (by norm_num) p hp M (fun x => (hM x).1) (fun x => (hM x).2)
      hX hnp _ (by positivity) hbefore 160
  have hboth : ListProbeBound (X * X) (mixedTestFamily V)
      (2 * ((7 / 8 : ℝ) ^ 160 * ((1 / 4096 : ℝ) ^ 2)⁻¹)) := by
    rw [two_mul]
    exact listProbe_union hafter (listProbe_adjoint hafter)
  refine ⟨mixedTestFamily_real e he V, ?_⟩
  intro z
  exact (stateProbe_of_probe_bound e he hexp hρ.posSemidef _ (by positivity)
    hboth z).trans (by norm_num)


end Papers.LowTotalDegree.BCSHalting
