module

public import Papers.LowTotalDegree.BCSHalting.ALTActualKeptClasses
public import Papers.LowTotalDegree.BCSHalting.ALTClassProjectionFrame
public import Papers.LowTotalDegree.BCSHalting.ALTActualResidualLine
public import Papers.LowTotalDegree.BCSHalting.ALTActualDiagonalTrim
public import Papers.LowTotalDegree.BCSHalting.ALTClassLineErrorConstants
import Mathlib.Tactic

/-! The chosen physical class units realize uniform local estimates in
the diagonal, high off-diagonal and low off-diagonal cases. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTClassUnitLocalBounds

open Matrix Round ALTClassFrames ALTClassProjectionFrame ALTDiagonalPowerDecay
open ALTFiniteExpandingPartition ALTActualKeptClasses ALTActualHighEquivalence
open ALTActualBadBlockDeletion ALTActualResidualLine ALTActualDiagonalTrim
open ALTMatrixSmoothing ALTMatrixHilbert ALTClassLineErrorConstants
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d k C : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty k] [Nonempty d]
variable [Fintype C] [DecidableEq C]
variable (U : k → unitary (Matrix d d ℂ)) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
variable (n r : C → ℕ)
local notation "M" => Matrix d d ℂ
local notation "I" => Fin D.kept ⊕ Fin D.discarded

omit [Fintype C] [DecidableEq C] [Nonempty d] in
theorem unit_norm (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) (c : C) (i j : Fin (n c)) :
    ‖units n r V c i j‖ = √(r c : ℝ) := by
  have h := unitAt_trace_gram n r V hg (⟨c, i, j⟩ : UIndex n)
  change ((units n r V c i j)ᴴ * units n r V c i j).trace = (r c : ℂ) at h
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
  classical
  rw [ALTProjectionThreshold.frobenius_sq_trace, h, Complex.natCast_re,
    Real.sq_sqrt (by positivity)]

omit [DecidableEq d] [Fintype C] [DecidableEq C] [Nonempty d] in
theorem diagonal_unit_rank (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) (c : C) (j : Fin (n c)) :
    IsProj (units n r V c j j) ∧ (units n r V c j j).rank = r c := by
  refine ⟨⟨units_star n r V c j j, ?_⟩, ?_⟩
  · rw [units_mul n r V hg, ite_eq_left rfl]
  · rw [units, Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self, hg.1,
      Matrix.rank_one, Fintype.card_fin]

omit [Fintype C] [DecidableEq C] in
theorem same_bounds (N : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 65536)
    (hgap : gap ≤ 1) (hσ : √((1 - gap) ^ N) ≤ ρ ^ 4)
    (place : Slot n → I) (hInj : Function.Injective place)
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (hg : Gram n r V)
    (hr : ∀ c, 0 < r c) (hne : ∀ a, D.block (place a) ≠ 0)
    (hV : ∀ c j, D.block (place ⟨c, j⟩) * V c j = V c j)
    (hRk : ∀ c j, (1 - 3 * ρ) * ((D.block (place ⟨c, j⟩)).rank : ℝ) ≤ r c)
    (hRel : ∀ c i j, High U gap edit D N ρ (place ⟨c, i⟩) (place ⟨c, j⟩))
    (hClean : ∀ c i j, i ≠ j → ¬ BadEigenvalue U gap edit D N ρ (place ⟨c, i⟩) (place ⟨c, j⟩))
    (hRes : ∀ c i j, let W := units n r V c i j
      ‖(transition D.units ^ N) W - W‖ ≤ 56 * √ρ * √(r c : ℝ))
    (c : C) (i j : Fin (n c)) (X : M)
    (hXL : D.block (place ⟨c, i⟩) * X = X) (hXR : X * D.block (place ⟨c, j⟩) = X) :
    let W := units n r V c i j
    ‖(transition D.units ^ N) X - ((Wᴴ * X).trace / (Wᴴ * W).trace) • W‖ ≤
      113 * √ρ * ‖X‖ := by
  let W := units n r V c i j
  have hN : ‖W‖ = √(r c : ℝ) := unit_norm n r V hg c i j
  have hne' : W ≠ 0 := norm_pos_iff.mp (hN.symm ▸ Real.sqrt_pos.2 (by exact_mod_cast hr c))
  have hWL : D.block (place ⟨c, i⟩) * W = W :=
    unitAt_left_support n r V ⟨c, i, j⟩ _ (hV c i)
  have hWR : W * D.block (place ⟨c, j⟩) = W :=
    unitAt_right_support n r V ⟨c, i, j⟩ _ (D.block_projection _).1 (hV c j)
  by_cases he : i = j
  · subst j
    have hW : IsProj W ∧ W.rank = r c := diagonal_unit_rank n r V hg c i
    have h := actual_diagonal_trim U gap edit hgap D N (place ⟨c, i⟩) (hne _)
      W X hW.1 hne' hWL hXL hXR
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hp : 0 < (D.block (place ⟨c, i⟩)).rank :=
      Nat.pos_of_ne_zero (ALTAssemblyRankLoss.rank_nonzero_of_proj_ne_zero _
        (D.block_projection _) (hne _)).ne
    have hp' : (0 : ℝ) < (D.block (place ⟨c, i⟩)).rank := by exact_mod_cast hp
    rw [hW.2]
    have hh := diagonal_rectangle_constant ρ _ _ _ hρ (by linarith) hσ hp' (hRk c i)
    exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg ρ))
  · have hij : place ⟨c, i⟩ ≠ place ⟨c, j⟩ := fun h =>
      he (by simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using hInj h)
    have hHigh := (has_high_iff U gap edit D N ρ _ _ (hne _)).2 (hRel c i j)
    have hB := actual_same_class_rectangle U gap edit D N _ _ hgap (hne _) (hne _) ρ (56 * √ρ)
      hρ (by linarith) hσ hij (hClean c i j he) hHigh W X ⟨hWL, hWR⟩ hne'
      (by simpa only [hN] using hRes c i j) ⟨hXL, hXR⟩
    refine hB.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact high_rectangle_constant ρ hρ (by linarith)

end Papers.LowTotalDegree.BCSHalting.ALTClassUnitLocalBounds
