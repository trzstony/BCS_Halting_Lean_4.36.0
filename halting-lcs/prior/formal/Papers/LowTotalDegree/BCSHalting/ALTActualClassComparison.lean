module

public import Papers.LowTotalDegree.BCSHalting.ALTClassUnitLocalBounds
public import Papers.LowTotalDegree.BCSHalting.ALTLocalToAmbientComparison
import Mathlib.Tactic

/-! Sum the exact class-rectangle comparison over all retained slots. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualClassComparison

open Matrix Round ALTMatrixSmoothing ALTMatrixHilbert ALTClassFrames ALTFiniteExpandingPartition
open ALTActualKeptClasses ALTActualHighEquivalence ALTActualBadBlockDeletion
open ALTClassUnitLocalBounds ALTClassProjectionFrame ALTActualRectangleSpectrum
open ALTClassLineErrorConstants ALTLocalToAmbientComparison
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d k C : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
variable [Fintype C] [DecidableEq C]
variable (U : k → unitary (Matrix d d ℂ)) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
variable (n r : C → ℕ)
local notation "M" => Matrix d d ℂ
local notation "I" => Fin D.kept ⊕ Fin D.discarded

set_option maxHeartbeats 1250000 in
-- Register both actual physical supports after splitting the class label.
omit [Fintype C] in
omit [DecidableEq C] in
theorem local_error (N : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 65536)
    (hgap : gap ≤ 1) (hσ : √((1 - gap) ^ N) ≤ ρ ^ 4)
    (place : Slot n → I) (hInj : Function.Injective place)
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (hg : Gram n r V)
    (hr : ∀ c, 0 < r c) (hne : ∀ a, D.block (place a) ≠ 0)
    (hV : ∀ c j, D.block (place ⟨c, j⟩) * V c j = V c j)
    (hRk : ∀ c j, (1 - 3 * ρ) * ((D.block (place ⟨c, j⟩)).rank : ℝ) ≤ r c)
    (hRel : ∀ a b, High U gap edit D N ρ (place a) (place b) ↔ a.1 = b.1)
    (hClean : ∀ a b, ¬ BadEigenvalue U gap edit D N ρ (place a) (place b))
    (hRes : ∀ c i j, let W := units n r V c i j
      ‖(transition D.units ^ N) W - W‖ ≤ 56 * √ρ * √(r c : ℝ))
    (G : M →ₗ[ℂ] M)
    (hSame : ∀ c i j X, D.block (place ⟨c, i⟩) * X = X → X * D.block (place ⟨c, j⟩) = X →
      let W := units n r V c i j
      G X = ((Wᴴ * X).trace / (Wᴴ * W).trace) • W)
    (hDiff : ∀ a b : Slot n, a.1 ≠ b.1 → ∀ X,
      D.block (place a) * X = X → X * D.block (place b) = X → G X = 0)
    (a b : Slot n) (X : M) (hL : D.block (place a) * X = X) (hR : X * D.block (place b) = X) :
    let Y := (transition D.units ^ N) X - G X
    D.block (place a) * Y = Y ∧ Y * D.block (place b) = Y ∧ ‖Y‖ ≤ 113 * √ρ * ‖X‖ := by
  classical
  let F := transition D.units ^ N
  have hF : F X ∈ supported (D.block (place a)) (D.block (place b)) :=
    power_supported U gap edit D N _ _ X ⟨hL, hR⟩
  have hρ' : ρ ≤ 1 := by linarith
  have hBound : G X ∈ supported (D.block (place a)) (D.block (place b)) ∧
      ‖F X - G X‖ ≤ 113 * √ρ * ‖X‖ := by
    rcases a with ⟨c, i⟩
    rcases b with ⟨e, j⟩
    by_cases he : c = e
    · subst e
      let W := units n r V c i j
      rw [hSame c i j X hL hR]
      refine ⟨(supported _ _).smul_mem _ ?_, ?_⟩
      · exact ⟨unitAt_left_support n r V ⟨c, i, j⟩ _ (hV c i),
          unitAt_right_support n r V ⟨c, i, j⟩ _ (D.block_projection _).1 (hV c j)⟩
      · exact same_bounds U gap edit D n r N ρ hρ hSmall hgap hσ place hInj V hg hr hne hV hRk
          (fun c i j => (hRel ⟨c, i⟩ ⟨c, j⟩).2 rfl) (fun c i j _ => hClean ⟨c, i⟩ ⟨c, j⟩)
          hRes c i j X hL hR
    · rw [hDiff _ _ he X hL hR, sub_zero]
      refine ⟨(supported _ _).zero_mem, ?_⟩
      have h := no_high_bound U gap edit D N ρ _ _ (hne _) hρ
        (fun _ => hClean ⟨c, i⟩ ⟨e, j⟩) (fun hh => he ((hRel _ _).1 hh)) X hL hR
      exact h.trans (mul_le_mul_of_nonneg_right
        ((radius_le_sqrt ρ hρ hρ').trans (by nlinarith only [Real.sqrt_nonneg ρ])) (norm_nonneg _))
  have hY := (supported (D.block (place a)) (D.block (place b))).sub_mem hF hBound.1
  exact ⟨hY.1, hY.2, hBound.2⟩

end Papers.LowTotalDegree.BCSHalting.ALTActualClassComparison
