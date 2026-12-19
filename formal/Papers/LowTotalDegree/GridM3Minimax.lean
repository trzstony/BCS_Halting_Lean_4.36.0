module

public import Papers.LowTotalDegree.GridOuterM3
public import Papers.LowTotalDegree.GridCenteredMass
public import Papers.LowTotalDegree.RevisedTensor.HermitianBasis
import Mathlib.Tactic

/-! Exact M3-based minimax for the grid appendix. The geometric input is a
list-wise M3 hypothesis. No pair law, old threshold, or older weighted
one-vector endpoint is used to prove the new prediction threshold. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder BigOperators

set_option maxRecDepth 4096 in
set_option maxHeartbeats 280000 in
-- Assemble the exact centered outer score on the three rotated indices.
open scoped Classical in
theorem grid_weighted_one_vector_in_basis {I Q A N : Type} [Fintype I] [DecidableEq I] [Fintype Q]
    [Fintype A] [Nonempty A] [Fintype N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    (hexp : ∀ Y : Matrix N N ℂ, (∑ i, (Y * e i).trace • e i) = Y)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8)
    (hM3 : GridM3Budget p M X) :
    ∃ (u : N → ℂ) (g : Q → A), realForm (1 : Matrix N N ℂ) u u = 1 ∧
      7 / 8 < ∑ x, p x * realForm (M x (g x)) u u := by
  obtain ⟨n, hdepth⟩ : ∃ n : ℕ, n = 160 := ⟨160, rfl⟩
  by_contra! hn
  have hnp (u : N → ℂ) (hu : realForm (1 : Matrix N N ℂ) u u = 1) (g : Q → A) :
      (∑ x, p x * realForm (M x (g x)) u u) ≤ 7 / 8 := hn u g hu
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  have hK (x : Q) (a : A) : (K x a).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hs : 0 < (1 / 4096 : ℝ) := by norm_num
  have hδ₂ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 2 :=
    hδ.trans (by norm_num)
  obtain ⟨⟨P, T⟩, hPT, hP, hT, hm, hobj⟩ := select_state_covariances p
    hp M K hK hsq e he ho hexp hX ht hs (by norm_num) hδ₂
  have hpR : P ∈ realCovariance (I) := hPT.1.1
  have htR : T ∈ realCovariance (I) := hPT.2.1
  let W := covarianceColumn e P
  have hW : ∀ i, (W i).IsHermitian :=
    rotateList_hermitian _ (sqrt_is_real hpR.1 hpR.2) e he
  have hA : (∑ i, W i * W i) = covarianceMarginal e P :=
    covarianceColumn_marginal e hpR.1 hpR.2
  have hcap : (X * X - ∑ i, W i * W i).PosSemidef := by rw [hA]; exact hPT.1.2.1
  have hG : listGram e W = P := listGram_covarianceColumn e he ho hpR
  have hdef : (∑ i, blockDefect p M (W i)) ≤ (1 / 4096 : ℝ) ^ 2 := by
    rw [← listGram_defect p M e he hexp, hG]
    exact hPT.1.2.2
  let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 4096)
  let D := (CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹
  let Y := listGram e (checkedListPower p L
    (fun z : I × I => W z.1 * R * W z.2) n)
  let V := listGram e (mixedTestFamily (checkedListPower p L
    (fun z : I × I =>
      rotateList (CFC.sqrt D) W z.1 * R * W z.2) n))
  have hY := grid_checkedChallenger_feasible p hp hp1 M hM e W he hexp hW
    hX ht hcap hδ hM3 hdef
  rw [← hdepth] at hY
  have hYmem : Y ∈ listCovariances e (X * X) (blockCovarianceDefect e p M)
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
  have hV : V ∈ testCovariances (stateProbe e (X * X)) := by
    have hv := grid_checked_mixedTest_feasible p hp M hM hX hnp e he ho hexp
      hP hpR hPT.2 hPT.1.2.1
    rw [← hdepth] at hv
    exact hv
  have hscore := grid_challenger_centered_lower e X⁻¹ Y V P T hmY
    (hobj (Y, V) ⟨hYmem, hV⟩)
  obtain ⟨E, hE⟩ := normalized_test_real hpR.1 htR.1 hpR.2 htR.2
  have hE' : E.map Complex.ofReal = D := hE.symm
  have hEp : E.PosDef := real_posDef_of_complex (by rw [hE']; exact normalized_test_pd hP hT)
  obtain ⟨U, d, hU, hUl, hUr, hd, hdiag⟩ := real_spectral_coordinates E hEp
  rw [hE'] at hdiag
  have hR : R.IsHermitian := (challengerRoot_psd _ _ _).isHermitian
  have hdi := checked_outer_score_diagonal e he hexp p L X⁻¹ hP hT hpR htR
    hR U hU hUl hUr d hd hdiag n
  let Z := rotateList U W
  have hZ : ∀ i, (Z i).IsHermitian := rotateList_hermitian U hU W hW
  have hA' : (∑ i, Z i * Z i) = ∑ i, W i * W i := rotateList_square_sum W U hU hUr
  have hcapZ : (X * X - ∑ i, Z i * Z i).PosSemidef := by rw [hA']; exact hcap
  have hmZ : 1 - (1 / 4096 : ℝ) ≤ (∑ i, Z i * Z i).trace.re := by
    rw [hA', hA]
    exact hm
  have hdefZ : (∑ i, blockDefect p M (Z i)) ≤ (1 / 4096 : ℝ) ^ 2 := by
    rw [← listGram_defect p M e he hexp, rotateList_gram_of_unitary e W U hU hUr, hG]
    exact hPT.1.2.2
  have hpair := challengerPair_defect p hp hp1 M K hK hsq
    (fun x => (hM x).2) Z hZ hX hs
  dsimp only at hpair
  rw [hA'] at hpair
  have hp' := hpair.trans (show _ ≤ 3 * (1 / 4096 : ℝ) ^ 2 by
    have hh := mul_le_mul_of_nonneg_left hδ (sq_nonneg (1 / 4096 : ℝ))
    linarith only [hdefZ, hh])
  -- The mixed covariance pairing is exactly the appended checked-list mass.
  have hCov := checked_covarianceGram_eq_mass e he hexp p L X⁻¹ R
    hX.posSemidef.inv.isHermitian P hpR U hU hUr n
  dsimp only at hdi hCov
  let H := CheckPath Q A Unit n
  let A (j : (H × (I × I)) × I) :=
    checkAlong p L n j.1.1 (challengerPair Z R j.1.2.1 j.1.2.2) * X⁻¹ * Z j.2
  let q (j : (H × (I × I)) × I) := outerWeight d j.1.2.1 j.1.2.2 j.2
  have hId : covGram e X⁻¹ Y P = ∑ j, rectSquare (A j) := by
    rw [Fintype.sum_prod_type]
    exact hCov
  have hEntry :
      (∑ z : (H × (I × I)) × (I × (N × N)),
        q (z.1, z.2.1) * Complex.normSq (A (z.1, z.2.1) z.2.2.1 z.2.2.2)) =
        ∑ j, q j * rectSquare (A j) := by
    simpa only [add_sub_cancel_right] using
      centered_entries_eq_trace (fun a i => q (a, i) + 1 / 2) (fun a i => A (a, i))
  have hdiag :
      weightedScore (fun z : I × (I × (N × N)) =>
        pairProduct e X⁻¹ z.1 z.2.1 z.2.2.1 z.2.2.2) Y V P T ≤
        ∑ j, q j * rectSquare (A j) := by
    rw [← hEntry]
    exact hdi
  have hcenter : -(28 / 4096 : ℝ) ≤ ∑ j, (q j - 1 / 2) * rectSquare (A j) := by
    rw [hId] at hscore
    simp only [sub_mul, sum_sub_distrib, ← Finset.mul_sum]
    linarith only [hscore, hdiag]
  have hrem := grid_centered_outer_removal p hp hp1 M hM Z hZ hX ht hcapZ hmZ hδ hM3 d hd
  dsimp only at hrem
  rw [← hdepth, hA'] at hrem
  exact grid_four_copy_contradiction Z hZ hX ht d hd hcapZ hmZ (hrem hp' hcenter)


open scoped Classical in
/-- The exact faithful-support one-vector threshold, with the complete
M3 operator estimate as its only geometric premise. -/
theorem grid_weighted_one_vector_faithful {Q A N : Type} [Fintype Q]
    [Fintype A] [Nonempty A] [Fintype N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8)
    (hM3 : GridM3Budget p M X) :
    ∃ (u : N → ℂ) (g : Q → A), realForm (1 : Matrix N N ℂ) u u = 1 ∧
      7 / 8 < ∑ x, p x * realForm (M x (g x)) u u := by
  obtain ⟨e, he, ho, hexp⟩ := exists_complete_hermitian_basis N
  exact grid_weighted_one_vector_in_basis p hp hp1 M hM e he ho hexp hX ht hδ hM3

end Papers.LowTotalDegree.Grid
