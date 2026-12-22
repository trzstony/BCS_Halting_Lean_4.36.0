module

public import Papers.LowTotalDegree.BCSHalting.ALTActualBadBlockDeletion
public import Papers.LowTotalDegree.BCSHalting.ALTActualIdempotentDefect
import Mathlib.Tactic

/-! Actual asymptotically negligible deletion. The single vanishing
scale dominates both the uniform idempotence defect and the common
scalar diagonal error, with the literal ALT fourth-root choice. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualEventualDeletion

open Matrix Filter ALTActualGapSmoothing ALTTracialTransition TracialHilbertAction
open ALTTracialEnergy ALTFiniteExpandingPartition ALTActualBadBlockDeletion
open ALTActualIdempotentDefect ALTActualDiagonalDefect ALTCompletedReblock
open ALTDiagonalPowers ALTMatrixSmoothing TracialMatrixQuotient
open TracialDenseBounds ALTContractionLift HilbertFixedProjection
open scoped Matrix.Norms.Frobenius ComplexOrder Topology InnerProductSpace

variable {k : Type} [Fintype k] [Nonempty k]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

theorem actual_eventual_deletion_joint [NormOneClass (ALTLazyOperatorBridge.Op dim Ω)]
    (U : k → Units dim) (gap : ℝ) (hGap : 0 < gap) (hGap' : gap ≤ 1)
    (β : ℕ → ℝ) (D : ∀ i, ExpandingPartition (fun j => U j i) gap (β i))
    (hβ : Tendsto β Ω (𝓝 0)) (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hΩ : (↑Ω : Filter ℕ) ≤ atTop)
    (hdim : ∀ᶠ i in (↑Ω : Filter ℕ), 0 < dim i)
    (hg : ∀ x ∈ (HilbertFixedProjection.fixedSubspace (isoFamily dim Ω U))ᗮ,
      κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x) :
    ∃ (N : ℕ → ℕ) (ρ : ℕ → ℝ), Tendsto N Ω atTop ∧ Tendsto ρ Ω (𝓝 0) ∧
      (∀ X : ∀ i, Test dim i,
        dense dim Ω (variablePower dim (reblocked dim U gap β D) N (boundedLift dim X)) =
          familyProjection dim Ω U (dense dim Ω (boundedLift dim X))) ∧
      ∀ᶠ i in (↑Ω : Filter ℕ), 0 < ρ i ∧ ρ i ≤ 1 / 65536 ∧
        Real.sqrt ((1 - gap) ^ N i) ≤ (ρ i) ^ 4 ∧ ∃ deleted : Finset (Fin (D i).kept ⊕
          Fin (D i).discarded),
        (∑ j ∈ deleted, (((D i).block j).rank : ℝ)) / dim i ≤ 64 * (ρ i) ^ 2 ∧
        ∀ j l, BadEigenvalue (fun g => U g i) gap (β i) (D i) (N i) (ρ i) j l →
          j ∈ deleted ∨ l ∈ deleted := by
  obtain ⟨N, hN, hInd⟩ := reblocked_coordinate_powers dim Ω U gap β D hβ κ hκ hκ' hΩ hg
  obtain ⟨δ, hδ, hδ₀, hDef⟩ := idempotent_defect_uniform dim Ω (reblocked dim U gap β D) N
    (familyProjection dim Ω U) (expectation_idempotent _) hInd
  let σ (i : ℕ) := Real.sqrt ((1 - gap) ^ N i)
  have hσ : Tendsto σ Ω (𝓝 0) := scalar_decay_rate_tendsto Ω gap hGap hGap' N hN
  let a (i : ℕ) := δ i + σ i + 1 / ((i : ℝ) + 1)
  have ha₀ (i : ℕ) : 0 < a i := by
    dsimp [a, σ]
    exact add_pos_of_nonneg_of_pos (add_nonneg (hδ₀ i) (Real.sqrt_nonneg _)) (by positivity)
  have ha : Tendsto a Ω (𝓝 0) := by
    have h : Tendsto (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) Ω (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_id.mono_left hΩ)
    simpa only [add_zero, id_def] using (hδ.add hσ).add h
  let ρ (i : ℕ) := Real.sqrt (Real.sqrt (a i))
  have hρ : Tendsto ρ Ω (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp ha
    have h' := Real.continuous_sqrt.continuousAt.tendsto.comp h
    simpa only [Function.comp_def, Real.sqrt_zero] using h'
  have hPos (i : ℕ) : 0 < ρ i := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (ha₀ i))
  have hFour (i : ℕ) : ρ i ^ 4 = a i := by
    dsimp [ρ]
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (ha₀ i).le]
  refine ⟨N, ρ, hN, hρ, hInd, ?_⟩
  filter_upwards [hdim, hρ.eventually_le_const (show (0 : ℝ) < 1 / 65536 by norm_num)] with i hi hs
  have hSmall : ρ i ≤ 1 / 2 := hs.trans (by norm_num)
  let _ : Nonempty (Fin (dim i)) := ⟨⟨0, hi⟩⟩
  have hDim' : 0 < (dim i : ℝ) := by exact_mod_cast hi
  have hσi : σ i ≤ ρ i ^ 2 / 2 := by
    have hA : σ i ≤ a i := by
      dsimp [a]
      linarith only [hδ₀ i, (show (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) by positivity)]
    apply hA.trans
    rw [← hFour i, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_two (ρ i ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith only [hSmall, (hPos i).le, mul_nonneg (hPos i).le (sub_nonneg.mpr hSmall)]
  have hDef' (X : Test dim i) :
      ‖(transition (D i).units ^ N i) ((transition (D i).units ^ N i) X.1) -
        (transition (D i).units ^ N i) X.1‖ ^ 2 ≤ (Fintype.card (Fin (dim i)) : ℝ) * δ i ^ 2 := by
    have h := hDef i X
    change norm₂ dim i (((transition (D i).units ^ (N i + N i)) X.1) -
      (transition (D i).units ^ N i) X.1) ≤ δ i at h
    rw [pow_add, mul_apply_eq_comp, norm₂, div_le_iff₀ (Real.sqrt_pos.mpr hDim')] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa only [mul_pow, Real.sq_sqrt hDim'.le, Fintype.card_fin, mul_comm] using hs
  obtain ⟨deleted, hMass, hStill⟩ := actual_bad_block_deletion (fun j => U j i)
    gap (β i) hGap' (D i) (N i) (ρ i) (δ i) (hPos i) hσi (fun X hX => hDef' ⟨X, hX⟩)
  have hσ4 : σ i ≤ ρ i ^ 4 := by
    rw [hFour i]
    dsimp [a]
    linarith only [hδ₀ i, (show (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) by positivity)]
  refine ⟨hPos i, hs, hσ4, deleted, ?_, hStill⟩
  simp only [Fintype.card_fin] at hMass
  apply hMass.trans
  apply (div_le_iff₀ (pow_pos (hPos i) 6)).mpr
  have hA : δ i ≤ a i := by
    dsimp [a, σ]
    have hnon : 0 ≤ Real.sqrt ((1 - gap) ^ N i) := Real.sqrt_nonneg _
    linarith only [hnon, (show (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) by positivity)]
  rw [← hFour i] at hA
  have hBound := pow_le_pow_left₀ (hδ₀ i) hA 2
  calc
    _ ≤ 64 * ((ρ i) ^ 4) ^ 2 := mul_le_mul_of_nonneg_left hBound (by norm_num)
    _ = _ := by ring

theorem actual_eventual_deletion [NormOneClass (ALTLazyOperatorBridge.Op dim Ω)]
    (U : k → Units dim) (gap : ℝ) (hGap : 0 < gap) (hGap' : gap ≤ 1)
    (β : ℕ → ℝ) (D : ∀ i, ExpandingPartition (fun j => U j i) gap (β i))
    (hβ : Tendsto β Ω (𝓝 0)) (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hΩ : (↑Ω : Filter ℕ) ≤ atTop)
    (hdim : ∀ᶠ i in (↑Ω : Filter ℕ), 0 < dim i)
    (hg : ∀ x ∈ (HilbertFixedProjection.fixedSubspace (isoFamily dim Ω U))ᗮ,
      κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x) :
    ∃ (N : ℕ → ℕ) (ρ : ℕ → ℝ), Tendsto N Ω atTop ∧ Tendsto ρ Ω (𝓝 0) ∧
      ∀ᶠ i in (↑Ω : Filter ℕ), ∃ deleted : Finset (Fin (D i).kept ⊕ Fin (D i).discarded),
        (∑ j ∈ deleted, (((D i).block j).rank : ℝ)) / dim i ≤ 64 * (ρ i) ^ 2 ∧
        ∀ j l, BadEigenvalue (fun g => U g i) gap (β i) (D i) (N i) (ρ i) j l →
          j ∈ deleted ∨ l ∈ deleted := by
  obtain ⟨N, ρ, hN, hρ, _, h⟩ :=
    actual_eventual_deletion_joint dim Ω U gap hGap hGap' β D hβ κ hκ hκ' hΩ hdim hg
  exact ⟨N, ρ, hN, hρ, h.mono (fun _ hi => hi.2.2.2)⟩

end Papers.LowTotalDegree.BCSHalting.ALTActualEventualDeletion
