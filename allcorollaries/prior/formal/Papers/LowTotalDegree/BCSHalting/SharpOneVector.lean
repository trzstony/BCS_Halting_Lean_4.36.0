module

public import Papers.LowTotalDegree.BCSHalting.SharpOuterRemoval
public import Papers.LowTotalDegree.BCSHalting.SharpScoreMass
public import Papers.LowTotalDegree.BCSHalting.SharpChallenger
import Mathlib.Tactic

/-! The faithful-support weighted one-vector argument, assembling M10–M16. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {Q A N S G : Type*} [Fintype Q] [Fintype A] [Fintype N]
  [Fintype S] [Fintype G] [Nonempty A]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
-- Assemble the actual feasible challenger and its rotated third-position score.
open scoped Classical in
private theorem sharp_one_vector_in_basis {I : Type*} [Fintype I] [DecidableEq I]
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
    (hδ : blockDefect law.point M X ≤ (1 / 4096 : ℝ) ^ 8) :
    ∃ (u : N → ℂ) (g : Q → A), realForm (1 : Matrix N N ℂ) u u = 1 ∧
      7 / 8 < ∑ x, law.point x * realForm (M x (g x)) u u := by
  by_contra! hn
  have hnp (u : N → ℂ) (hu : realForm (1 : Matrix N N ℂ) u u = 1) (g : Q → A) :
      (∑ x, law.point x * realForm (M x (g x)) u u) ≤ 7 / 8 := hn u g hu
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  have hK (x : Q) (a : A) : (K x a).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hs : 0 < (1 / 4096 : ℝ) := by norm_num
  have hδ₂ : blockDefect law.point M X ≤ (1 / 4096 : ℝ) ^ 2 :=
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
  have hdef : (∑ i, blockDefect law.point M (W i)) ≤ (1 / 4096 : ℝ) ^ 2 := by
    rw [← listGram_defect law.point M e he hexp, hG]
    exact hPT.1.2.2
  let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 4096)
  let D := (CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹
  let Y := listGram e (checkedListPower law.point L
    (fun z : I × I => W z.1 * R * W z.2) 160)
  let V := listGram e (mixedTestFamily (checkedListPower law.point L
    (fun z : I × I =>
      rotateList (CFC.sqrt D) W z.1 * R * W z.2) 160))
  have hY := sharpChallenger_feasible law f B hB hcoll M hM havg e W he hexp hW
    hX ht hcap hδ hdef
  have hYmem : Y ∈ listCovariances e (X * X) (blockCovarianceDefect e law.point M)
      (1 / 4096) := hY.1
  have hmY' : covMass e P - 26 * (1 / 4096 : ℝ) ^ 2 ≤ Y.trace.re := by
    rw [show covMass e P = (covarianceMarginal e P).trace.re from rfl, ← hA]
    exact hY.2
  have htrace (J : Matrix (I) (I) ℂ) :
      covMass e J = J.trace.re := by
    change (covarianceMarginal e J).trace.re = J.trace.re
    apply congrArg Complex.re
    simp only [covarianceMarginal, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ho,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rfl
  have hmY : covMass e P - 26 * (1 / 4096 : ℝ) ^ 2 ≤ covMass e Y := by
    rw [htrace Y]
    exact hmY'
  have hV : V ∈ testCovariances (stateProbe e (X * X)) :=
    sharp_mixedTest_feasible law.point law.point_nonneg M hM hX hnp e he ho hexp
      hP hpR hPT.2 hPT.1.2.1
  have hscore := sharp_challenger_centered_lower e hX ht Y V P T hPT.1.2.1 hYmem.2.1 hm hmY
    (hobj (Y, V) ⟨hYmem, hV⟩)
  obtain ⟨E, hE⟩ := normalized_test_real hpR.1 htR.1 hpR.2 htR.2
  have hE' : E.map Complex.ofReal = D := hE.symm
  have hEp : E.PosDef := real_posDef_of_complex (by rw [hE']; exact normalized_test_pd hP hT)
  obtain ⟨U, d, hU, hUl, hUr, hd, hdiag⟩ := real_spectral_coordinates E hEp
  rw [hE'] at hdiag
  have hR : R.IsHermitian := (challengerRoot_psd _ _ _).isHermitian
  let Z := rotateList U W
  have hZ : ∀ i, (Z i).IsHermitian := rotateList_hermitian U hU W hW
  have hA' : (∑ i, Z i * Z i) = ∑ i, W i * W i := rotateList_square_sum W U hU hUr
  have hcapZ : (X * X - ∑ i, Z i * Z i).PosSemidef := by rw [hA']; exact hcap
  have hmZ : 1 - (1 / 4096 : ℝ) ≤ (∑ i, Z i * Z i).trace.re := by
    rw [hA', hA]
    exact hm
  have hdefZ : (∑ i, blockDefect law.point M (Z i)) ≤ (1 / 4096 : ℝ) ^ 2 := by
    rw [← listGram_defect law.point M e he hexp, rotateList_gram_of_unitary e W U hU hUr, hG]
    exact hPT.1.2.2
  have hsum := (checkedChallenger_one_sixty law f B hB hcoll M hM havg Z hZ
    hX ht hcapZ hδ hdefZ).2.2
  rw [hA'] at hsum
  let Y₀ (n : ℕ) := listGram e (checkedListPower law.point L
    (fun z : I × I => W z.1 * R * W z.2) n)
  let V₀ (n : ℕ) := listGram e (mixedTestFamily (checkedListPower law.point L
    (fun z : I × I => rotateList (CFC.sqrt D) W z.1 * R * W z.2) n))
  have finish (n : ℕ) (hscore_n :
      -28 * (1 / 4096 : ℝ) ≤ weightedScore (fun j : I × (I × (N × N)) =>
        pairProduct e X⁻¹ j.1 j.2.1 j.2.2.1 j.2.2.2) (Y₀ n) (V₀ n) P T -
        covGram e X⁻¹ (Y₀ n) P / 2) :
      -28 * (1 / 4096 : ℝ) ≤
        ∑ j : (CheckPath Q A Unit n × (I × I)) × (I × (N × N)),
          (outerWeight d j.1.2.1 j.1.2.2 j.2.1 - 1 / 2) *
            Complex.normSq ((checkAlong law.point L n j.1.1 (Z j.1.2.1 * R * Z j.1.2.2) *
              X⁻¹ * Z j.2.1) j.2.2.1 j.2.2.2) := by
    let J := CheckPath Q A Unit n × (I × I)
    let C (j : J) := checkAlong law.point L n j.1 (Z j.2.1 * R * Z j.2.2)
    have hCY : listGram e C = Y₀ n := checkedPair_rotation_gram e W R law.point L U hU hUr n
    have hmass := appended_covariance_mass e he hexp C Z hZ X⁻¹
      hX.posSemidef.inv.isHermitian (hA'.trans hA)
    rw [hCY] at hmass
    let V' (j : J × (I × (N × N))) :=
      Complex.normSq ((C j.1 * X⁻¹ * Z j.2.1) j.2.2.1 j.2.2.2)
    have hentry : (∑ j, V' j) = covGram e X⁻¹ (Y₀ n) P := by
      rw [← hmass]
      simp only [V', Fintype.sum_prod_type, rectSquare_entries]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
    change -28 * (1 / 4096 : ℝ) ≤ ∑ j : J × (I × (N × N)),
      (outerWeight d j.1.2.1 j.1.2.2 j.2.1 - 1 / 2) * V' j
    simp only [sub_mul, sum_sub_distrib]
    rw [← Finset.mul_sum, hentry, show (1 / 2 : ℝ) * covGram e X⁻¹ (Y₀ n) P =
      covGram e X⁻¹ (Y₀ n) P / 2 by ring]
    have hdi := checked_outer_score_diagonal e he hexp law.point L X⁻¹ hP hT hpR htR
      hR U hU hUl hUr d hd hdiag n
    exact hscore_n.trans (sub_le_sub_right hdi _)
  have contradiction_at (n : ℕ) (hn : n ≤ 160)
      (hbudget : (∑ j ∈ range n, ∑ i, blockDefect law.point M
        (checkedListPower law.point L (fun z : I × I => challengerPair Z R z.1 z.2) j i)) ≤
        13 * (1 / 4096 : ℝ) ^ 2)
      (hscore_n :
        -28 * (1 / 4096 : ℝ) ≤ weightedScore (fun j : I × (I × (N × N)) =>
          pairProduct e X⁻¹ j.1 j.2.1 j.2.2.1 j.2.2.2) (Y₀ n) (V₀ n) P T -
          covGram e X⁻¹ (Y₀ n) P / 2) : False := by
    have hrem := sharp_centered_outer_removal law.point law.point_nonneg law.point_total
      M hM Z hZ hX ht hcapZ hmZ hδ d hd n hn
    dsimp only at hrem
    rw [hA'] at hrem
    have hfour := sharp_centered_four_copy Z hZ hX ht hcapZ hmZ d hd
    exact (not_lt_of_ge hfour) (hrem hbudget (finish n hscore_n))
  exact contradiction_at 160 le_rfl hsum hscore

open scoped Classical in
theorem sharp_one_vector_faithful
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hδ : blockDefect law.point M X ≤ (1 / 4096 : ℝ) ^ 8) :
    ∃ (u : N → ℂ) (g : Q → A), realForm (1 : Matrix N N ℂ) u u = 1 ∧
      7 / 8 < ∑ x, law.point x * realForm (M x (g x)) u u := by
  obtain ⟨e, he, ho, hexp⟩ := exists_complete_hermitian_basis N
  exact sharp_one_vector_in_basis law f B hB hcoll M hM havg e he ho hexp hX ht hδ

end Papers.LowTotalDegree.BCSHalting
