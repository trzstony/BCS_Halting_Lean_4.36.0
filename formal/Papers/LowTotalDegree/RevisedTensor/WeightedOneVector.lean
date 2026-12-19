module

public import Papers.LowTotalDegree.RevisedTensor.OuterRemoval
public import Papers.LowTotalDegree.RevisedTensor.OuterVector
public import Papers.LowTotalDegree.RevisedTensor.ChallengerMix
import Mathlib.Tactic

/-! The faithful-support weighted one-vector argument, assembling M10–M16. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {Q A N S G : Type*} [Fintype Q] [Fintype A] [Fintype N]
  [Fintype S] [Fintype G] [Nonempty A]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
-- Assemble the actual feasible challenger and its rotated third-position score.
open scoped Classical in
private theorem weighted_one_vector_in_basis {I : Type*} [Fintype I] [DecidableEq I]
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    (hexp : ∀ Y : Matrix N N ℂ, (∑ i, (Y * e i).trace • e i) = Y)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hδ : blockDefect law.point M X ≤ (1 / 100000 : ℝ) ^ 8) :
    ∃ (u : N → ℂ) (g : Q → A), realForm (1 : Matrix N N ℂ) u u = 1 ∧
      3 / 4 < ∑ x, law.point x * realForm (M x (g x)) u u := by
  by_contra! hn
  have hnp (u : N → ℂ) (hu : realForm (1 : Matrix N N ℂ) u u = 1) (g : Q → A) :
      (∑ x, law.point x * realForm (M x (g x)) u u) ≤ 3 / 4 := hn u g hu
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  have hK (x : Q) (a : A) : (K x a).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hs : 0 < (1 / 100000 : ℝ) := by norm_num
  have hδ₂ : blockDefect law.point M X ≤ (1 / 100000 : ℝ) ^ 2 :=
    hδ.trans (by norm_num)
  obtain ⟨⟨P, T⟩, hPT, hP, hT, hm, hobj⟩ := select_state_covariances law.point
    law.point_nonneg M K hK hsq e he ho hexp hX ht hs (by norm_num) hδ₂
  have hpR : P ∈ realCovariance (I) := hPT.1.1
  have htR : T ∈ realCovariance (I) := hPT.2.1
  let W := covarianceColumn e P
  have hW : ∀ i, (W i).IsHermitian :=
    rotateList_hermitian _ (sqrt_is_real hpR.1 hpR.2) e he
  have hA : (∑ i, W i * W i) = covarianceMarginal e P :=
    covarianceColumn_marginal e hpR.1 hpR.2
  have hcap : (X * X - ∑ i, W i * W i).PosSemidef := by rw [hA]; exact hPT.1.2.1
  have hG : listGram e W = P := listGram_covarianceColumn e he ho hpR
  have hdef : (∑ i, blockDefect law.point M (W i)) ≤ (1 / 100000 : ℝ) ^ 2 := by
    rw [← listGram_defect law.point M e he hexp, hG]
    exact hPT.1.2.2
  let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 100000)
  let D := (CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹
  let Y := listGram e (checkedListPower law.point L
    (fun z : I × I => W z.1 * R * W z.2) 90)
  let V := listGram e (mixedTestFamily (checkedListPower law.point L
    (fun z : I × I =>
      rotateList (CFC.sqrt D) W z.1 * R * W z.2) 90))
  have hY := checkedChallenger_feasible law f B hB hcoll M hM havg e W he hexp hW
    hX ht hcap hδ hdef
  have hYmem : Y ∈ listCovariances e (X * X) (blockCovarianceDefect e law.point M)
      (1 / 100000) := hY.1
  have hmY' : covMass e P - 991 * (1 / 100000 : ℝ) ^ 2 ≤ Y.trace.re := by
    rw [show covMass e P = (covarianceMarginal e P).trace.re from rfl, ← hA]
    exact hY.2
  have htrace (J : Matrix (I) (I) ℂ) :
      covMass e J = J.trace.re := by
    change (covarianceMarginal e J).trace.re = J.trace.re
    apply congrArg Complex.re
    simp only [covarianceMarginal, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ho,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rfl
  have hmY : covMass e P - 991 * (1 / 100000 : ℝ) ^ 2 ≤ covMass e Y := by
    rw [htrace Y]
    exact hmY'
  have hV : V ∈ testCovariances (stateProbe e (X * X)) :=
    checked_mixedTest_feasible law.point law.point_nonneg M hM hX hnp e he ho hexp
      hP hpR hPT.2 hPT.1.2.1
  have hscore := challenger_score_lower e hX ht Y V P T hPT.1.2.1 hYmem.2.1 hm hmY
    (hobj (Y, V) ⟨hYmem, hV⟩)
  obtain ⟨E, hE⟩ := normalized_test_real hpR.1 htR.1 hpR.2 htR.2
  have hE' : E.map Complex.ofReal = D := hE.symm
  have hEp : E.PosDef := real_posDef_of_complex (by rw [hE']; exact normalized_test_pd hP hT)
  obtain ⟨U, d, hU, hUl, hUr, hd, hdiag⟩ := real_spectral_coordinates E hEp
  rw [hE'] at hdiag
  have hR : R.IsHermitian := (challengerRoot_psd _ _ _).isHermitian
  have hdi := checked_outer_score_diagonal e he hexp law.point L X⁻¹ hP hT hpR htR
    hR U hU hUl hUr d hd hdiag 90
  let Z := rotateList U W
  have hZ : ∀ i, (Z i).IsHermitian := rotateList_hermitian U hU W hW
  have hA' : (∑ i, Z i * Z i) = ∑ i, W i * W i := rotateList_square_sum W U hU hUr
  have hcapZ : (X * X - ∑ i, Z i * Z i).PosSemidef := by rw [hA']; exact hcap
  have hmZ : 1 - (1 / 100000 : ℝ) ≤ (∑ i, Z i * Z i).trace.re := by
    rw [hA', hA]
    exact hm
  have hdefZ : (∑ i, blockDefect law.point M (Z i)) ≤ (1 / 100000 : ℝ) ^ 2 := by
    rw [← listGram_defect law.point M e he hexp, rotateList_gram_of_unitary e W U hU hUr, hG]
    exact hPT.1.2.2
  have hp := challengerPair_defect law.point law.point_nonneg law.point_total M K hK hsq
    (fun x => (hM x).2) Z hZ hX hs
  dsimp only at hp
  have hp' := hp.trans (show _ ≤ 3 * (1 / 100000 : ℝ) ^ 2 by
    have hh := mul_le_mul_of_nonneg_left hδ (sq_nonneg (1 / 100000 : ℝ))
    linarith only [hdefZ, hh])
  have hmass := state_pair_triple_mass Z hZ hX ht hcapZ
  apply four_copy_contradiction Z hZ hX ht d hd hcapZ
    (le_trans (by linarith only [hmZ]) hmass.1) hmass.2
  apply checked_outer_removal law f B hB hcoll M hM havg Z hZ hX ht hcapZ hmZ hδ d hd 90
    le_rfl hp'
  dsimp only at hdi
  rw [hA']
  change weightedScore _ Y V P T ≤ _ at hdi
  simp only [outerWeight, challengerPair]
  simp only [L, K, R, W] at hdi
  simp only [Z, W]
  simp only [pairProduct] at hscore
  refine hscore.trans_le (hdi.trans (le_of_eq ?_))
  generalize (90 : ℕ) = n
  rfl

open scoped Classical in
theorem weighted_one_vector_faithful
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hδ : blockDefect law.point M X ≤ (1 / 100000 : ℝ) ^ 8) :
    ∃ (u : N → ℂ) (g : Q → A), realForm (1 : Matrix N N ℂ) u u = 1 ∧
      3 / 4 < ∑ x, law.point x * realForm (M x (g x)) u u := by
  obtain ⟨e, he, ho, hexp⟩ := exists_complete_hermitian_basis N
  exact weighted_one_vector_in_basis law f B hB hcoll M hM havg e he ho hexp hX ht hδ

end Papers.LowTotalDegree.RevisedTensor
