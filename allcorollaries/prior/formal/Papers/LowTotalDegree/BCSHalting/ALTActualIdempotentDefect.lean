module

public import Papers.LowTotalDegree.BCSHalting.ALTActualSchwarz
public import Papers.LowTotalDegree.BCSHalting.ALTCompletedReblock
import Mathlib.Tactic

/-! A uniform vanishing idempotence defect for the actual block-reducing
smoothing powers, the first ultraproduct input of ALT Theorem 5.2. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualIdempotentDefect

open Filter Set Matrix TracialMatrixQuotient TracialDenseBounds TracialHilbertAction
open ALTTracialTransition ALTActualGapSmoothing ALTDiagonalPowers ALTContractionLift
open ALTMatrixSmoothing ALTActualSchwarz ALTCompletedReblock ALTFiniteExpandingPartition
open HilbertFixedProjection
open scoped Topology ComplexOrder

variable {k : Type} [Fintype k] [Nonempty k]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

theorem idempotent_defect_uniform (V : k → Units dim) (N : ℕ → ℕ)
    (P : L2 dim Ω →L[ℂ] L2 dim Ω) (hP : ∀ x, P (P x) = P x)
    (hInd : ∀ X : ∀ i, Test dim i,
      dense dim Ω (variablePower dim V N (boundedLift dim X)) =
        P (dense dim Ω (boundedLift dim X))) :
    ∃ δ : ℕ → ℝ, Tendsto δ Ω (𝓝 0) ∧ (∀ i, 0 ≤ δ i) ∧
      ∀ i (X : Test dim i), powerDiff dim V i (N i + N i) (N i) X ≤ δ i := by
  let (i : ℕ) : Nonempty (Test dim i) := ⟨zeroTest dim i⟩
  let e (i : ℕ) (X : Test dim i) := powerDiff dim V i (N i + N i) (N i) X
  apply UniformSmoothingSlack.exists_uniform (↑Ω : Filter ℕ) (Test dim) e
  · intro i X
    exact norm₂_nonneg _ _ _
  · intro i
    exact ⟨2, fun _ ⟨X, hX⟩ => hX ▸ powerDiff_le_two dim V i (N i + N i) (N i) X⟩
  · intro X
    let Y (i : ℕ) : Test dim i :=
      ⟨(transition (fun g => V g i) ^ N i) (X i).1,
        power_preserves_contraction _ _ _ (X i).2⟩
    have hY : boundedLift dim Y = variablePower dim V N (boundedLift dim X) :=
      Subtype.ext (by rfl)
    have hYY : dense dim Ω (variablePower dim V N (boundedLift dim Y)) =
        dense dim Ω (boundedLift dim Y) := by
      rw [hInd Y, hY, hInd X]
      exact hP _
    have hLim := dense_dist_limit dim Ω (variablePower dim V N (boundedLift dim Y))
      (boundedLift dim Y)
    rw [hYY, sub_self, norm_zero] at hLim
    have he (i : ℕ) : e i (X i) =
        norm₂ dim i ((variablePower dim V N (boundedLift dim Y)).val i -
          (boundedLift dim Y).val i) :=
      by
        unfold e powerDiff
        rw [pow_add, mul_apply_eq_comp]
        rfl
    exact hLim.congr (fun i => (he i).symm)

theorem actual_defect_of_reblocked_powers [NormOneClass (ALTLazyOperatorBridge.Op dim Ω)]
    (U : k → Units dim) (gap : ℝ) (β : ℕ → ℝ)
    (D : ∀ i, ExpandingPartition (fun j => U j i) gap (β i))
    (hβ : Tendsto β Ω (𝓝 0)) (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hΩ : (↑Ω : Filter ℕ) ≤ atTop)
    (hg : ∀ x ∈ (fixedSubspace (isoFamily dim Ω U))ᗮ,
      κ * ‖x‖ ^ 2 ≤ ALTTracialEnergy.completedEnergy dim Ω U x) :
    ∃ N : ℕ → ℕ, Tendsto N Ω atTop ∧
      ∃ δ : ℕ → ℝ, Tendsto δ Ω (𝓝 0) ∧ (∀ i, 0 ≤ δ i) ∧
      ∀ i (X : Test dim i),
        powerDiff dim (reblocked dim U gap β D) i (N i + N i) (N i) X ≤ δ i := by
  obtain ⟨N, hN, hInd⟩ := reblocked_coordinate_powers dim Ω U gap β D hβ κ hκ hκ' hΩ hg
  exact ⟨N, hN, idempotent_defect_uniform dim Ω (reblocked dim U gap β D) N
    (familyProjection dim Ω U) (expectation_idempotent _) hInd⟩

end Papers.LowTotalDegree.BCSHalting.ALTActualIdempotentDefect
