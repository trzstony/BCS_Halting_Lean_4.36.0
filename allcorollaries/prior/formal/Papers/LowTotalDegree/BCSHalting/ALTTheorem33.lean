module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventFamily
public import Papers.LowTotalDegree.BCSHalting.ALTResolventThresholdNumerics
import Mathlib.Tactic

/-! ALT Lemma 3.3: a common family of actual threshold projections with
rank, normalized boundary energy, overlap, and coverage estimates. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTTheorem33

open Matrix ALTTraceCoverage ALTSpectralRankTrace ALTHermitianCoarea
open ALTNormalizedCoarea ALTPositiveResolventSteps ALTResolventBoundarySymmetry ALTResolventCoverage
open ALTResolventFamily ALTResolventThresholdNumerics ALTProjectionThreshold
open scoped MatrixOrder ComplexOrder

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]

local notation "Mat" => Matrix n n ℂ

theorem resolvent_family_improvement [Nonempty n] [Nonempty k] (U : k → unitary Mat)
    (F : ℕ → Mat) (hF : ∀ i, (F i).PosSemidef) (hF₂ : ∀ i, F i * F i = F i) (m : ℕ)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (hTrace : (∑ i : Fin (m + 1), normalizedTrace (F i.val)) ≤ 3)
    (hEnergy : (∑ i : Fin (m + 1), normalizedEnergy U (F i.val)) ≤ γ ^ 16) :
    ∃ Q : Fin m → Mat, ∃ hQ : (∑ i, Q i).PosSemidef,
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i, (Q i).rank ≤ (F (i.val + 1)).rank) ∧
      (∑ i, normalizedEnergy U (Q i)) ≤ 73 * γ ^ 2 ∧
      (∑ i, normalizedTrace
        (prefixSum F (i.val + 1) * prefixSum F (i.val + 1) * Q i)) ≤ 3 * γ ∧
      deficit hQ ≤ traceR (F 0) +
        lowCount (prefixSum F (m + 1)) (prefixSum_pos F hF (m + 1)) γ +
        7 * γ * Fintype.card n := by
  let lam := γ ^ 2
  have hL : 0 < lam := by unfold lam; positivity
  have hL' : lam ≤ 1 := pow_le_one₀ hγ.le (by linarith)
  let D (i : ℕ) := sequenceIncrement lam F i
  have hD (i : ℕ) : (D i).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sequenceIncrement_bounds lam hL F hF i).1
  have hD' (i : ℕ) : D i ≤ 1 := (sequenceIncrement_bounds lam hL F hF i).2
  have hT : (∑ i : Fin m, normalizedTrace (D (i.val + 1))) ≤ 1 :=
    increment_family_trace lam hL F hF m
  have hE : (∑ i : Fin m, normalizedEnergy U (D (i.val + 1))) ≤ 5288 * γ ^ 8 :=
    (normalizedEnergy_increment_family lam hL hL' m F hF hF₂ U).trans
      (scale_energy γ _ hγ hEnergy)
  obtain ⟨s, hs, hs', hsE⟩ := exists_common_normalized_threshold U
    (fun i : Fin m => D (i.val + 1)) (fun i => hD (i.val + 1)) γ (2 * γ) hγ (by linarith)
  let Q (i : Fin m) := spectralCut (hD (i.val + 1)).isHermitian s
  have hProj (i : Fin m) : (Q i)ᴴ = Q i ∧ Q i * Q i = Q i := spectralCut_isProj _ _
  let hQ : (∑ i, Q i).PosSemidef := Matrix.posSemidef_sum _ fun i _ =>
    projection_pos (Q i) (hProj i).1 (hProj i).2
  refine ⟨Q, hQ, hProj, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (ALTSpectralCutOrder.spectralCut_rank_le _ _ s (hγ.trans hs)).trans
      (increment_rank_le lam hL _ _ (prefixSum_pos F hF _) (hF _) (hF₂ _))
  · have hT₀ : 0 ≤ ∑ i : Fin m, normalizedTrace (D (i.val + 1)) :=
      Finset.sum_nonneg fun i _ => normalizedTrace_nonneg _ (hD (i.val + 1))
    exact threshold_energy γ _ _ _ hγ hγ' hT₀ hT hE hsE
  · have hOv (i : Fin m) :
        normalizedTrace (prefixSum F (i.val + 1) * prefixSum F (i.val + 1) * Q i) ≤
          γ * normalizedTrace (F (i.val + 1)) :=
      (threshold_overlap lam hL s (hγ.trans hs) F hF hF₂ _).trans
        (mul_le_mul_of_nonneg_right (overlap_coefficient γ s hγ hs.le)
          (normalizedTrace_nonneg _ (hF _)))
    have hTF : (∑ i : Fin m, normalizedTrace (F (i.val + 1))) ≤ 3 := by
      rw [Fin.sum_univ_succ] at hTrace
      exact (le_add_of_nonneg_left (normalizedTrace_nonneg _ (hF 0))).trans hTrace
    refine (Finset.sum_le_sum (fun i _ => hOv i)).trans ?_
    rw [← Finset.mul_sum, mul_comm 3 γ]
    exact mul_le_mul_of_nonneg_left hTF hγ.le
  · have hCov := coverage_deficit lam hL s (hγ.trans hs).le F hF m
    change deficit hQ ≤ traceR (D 0) + traceR (lam • ALTPositiveResolventSteps.resolvent lam
      (prefixSum F (m + 1))) + s * ∑ i : Fin m, ((D (i.val + 1)).rank : ℝ) at hCov
    have hRankD (i : ℕ) : ((D i).rank : ℝ) ≤ traceR (F i) := by
      rw [← rank_proj_trace _ (hF i).isHermitian (hF₂ i)]
      exact_mod_cast increment_rank_le lam hL _ _ (prefixSum_pos F hF i) (hF i) (hF₂ i)
    have h0 := (traceR_le_rank _ (hD 0).isHermitian (hD' 0)).trans (hRankD 0)
    have hR := resolvent_low_trace γ hγ _ (prefixSum_pos F hF (m + 1))
    have hN : 0 ≤ (∑ i : Fin m, ((D (i.val + 1)).rank : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hFd : (∑ i : Fin (m + 1), traceR (F i.val)) ≤ 3 * Fintype.card n := by
      have hd : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
      simp only [normalizedTrace_eq, ← Finset.sum_div, div_le_iff₀ hd] at hTrace
      exact hTrace
    have hFrm : (∑ i : Fin m, traceR (F (i.val + 1))) ≤ 3 * Fintype.card n := by
      rw [Fin.sum_univ_succ] at hFd
      exact (le_add_of_nonneg_left (Complex.nonneg_iff.mp (hF 0).trace_nonneg).1).trans hFd
    have hRF : (∑ i : Fin m, ((D (i.val + 1)).rank : ℝ)) ≤ 3 * Fintype.card n :=
      (Finset.sum_le_sum (fun i _ => hRankD (i.val + 1))).trans hFrm
    have hLast : (s * ∑ i : Fin m, ((D (i.val + 1)).rank : ℝ)) ≤ 6 * γ * Fintype.card n := by
      exact ((mul_le_mul_of_nonneg_right hs' hN).trans
        (mul_le_mul_of_nonneg_left hRF (by positivity))).trans_eq (by ring)
    exact hCov.trans ((add_le_add (add_le_add h0 hR) hLast).trans_eq (by ring))

end Papers.LowTotalDegree.BCSHalting.ALTTheorem33
