module

public import Papers.LowTotalDegree.BCSHalting.ALTActualKeptClasses
public import Papers.LowTotalDegree.BCSHalting.ALTFiniteClassIndex
public import Papers.LowTotalDegree.BCSHalting.ALTMinimumClassAssembly
import Mathlib.Tactic

/-! Select one physical least-rank frame in each actual high class,
and obtain the uniform frame residual and the per-block trace budget. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualClassFrames

open Matrix Round ALTClassFrames ALTActualHighEquivalence ALTActualHighBridge
open ALTFiniteExpandingPartition ALTMinimumClassAssembly ALTMatrixSmoothing
open ALTActualPowerProductEnergy ALTRectangularPartialBridge ALTAssemblyRankLoss
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d k C : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
variable [Fintype C] [DecidableEq C]
variable (U : k → unitary (Matrix d d ℂ)) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
variable (n : C → ℕ)
local notation "M" => Matrix d d ℂ
local notation "I" => Fin D.kept ⊕ Fin D.discarded

omit [Fintype C] [DecidableEq C] in
theorem exists_class_frames (N : ℕ) (ρ : ℝ) (hgap : gap ≤ 1)
    (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 65536) (hσ : √((1 - gap) ^ N) ≤ ρ ^ 4)
    (source : C → I) (place : Slot n → I) (hInj : Function.Injective place)
    (hS : ∀ c, D.block (source c) ≠ 0) (hP : ∀ a, D.block (place a) ≠ 0)
    (hMin : ∀ c j, (D.block (source c)).rank ≤ (D.block (place ⟨c, j⟩)).rank)
    (hRel : ∀ c j, High U gap edit D N ρ (place ⟨c, j⟩) (source c)) :
    let r := fun c => (D.block (source c)).rank
    ∃ V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ,
      Gram n r V ∧ (∀ c j, D.block (place ⟨c, j⟩) * V c j = V c j) ∧
      (∀ c j, (1 - 3 * ρ) * ((D.block (place ⟨c, j⟩)).rank : ℝ) ≤ r c) ∧
      ∀ c i j, let W := units n r V c i j
        ‖(transition D.units ^ N) W - W‖ ≤ 56 * √ρ * √(r c : ℝ) := by
  let r := fun c => (D.block (source c)).rank
  have hFrame (c : C) := ALTCornerGapFrame.exists_rank_frame (D.block (source c))
    (D.block_projection (source c))
  choose J hJ hJJ using hFrame
  have hSmall' : ρ ≤ 1 / 8 := by linarith
  have hBridge (c : C) (j : Fin (n c)) :
      (1 - 3 * ρ) * ((D.block (place ⟨c, j⟩)).rank : ℝ) ≤ r c ∧
        ∃ B : Bridge (D.block (place ⟨c, j⟩)) (D.block (source c)),
          √(dissipation (transition D.units ^ N) B.val) ≤ 14 * √ρ * √(r c : ℝ) := by
    obtain ⟨X, _, hL, hR, hN, lam, hLam, hE⟩ := hRel c j
    obtain ⟨hRk, B, hB⟩ := high_bridge_of_eigenvector U gap edit hgap D _ _ (hP ⟨c, j⟩)
      (hS c) N X hL hR hN lam ρ hρ hSmall' hσ hLam hE
    rw [max_eq_left (hMin c j), min_eq_right (hMin c j)] at hRk
    rw [max_eq_left (hMin c j)] at hB
    refine ⟨hRk, B, hB.trans ?_⟩
    have hSize : ((D.block (place ⟨c, j⟩)).rank : ℝ) ≤ 4 * (r c : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (show (1 / 4 : ℝ) ≤ 1 - 3 * ρ by linarith)
        (show 0 ≤ ((D.block (place ⟨c, j⟩)).rank : ℝ) by positivity)
      linarith only [h.trans hRk]
    have hRoot := Real.sqrt_le_sqrt hSize
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hRoot
    linarith only [mul_le_mul_of_nonneg_left hRoot (by positivity : 0 ≤ 7 * √ρ)]
  choose B hB using fun c j => (hBridge c j).2
  let V := frames n D.block source place B J
  have hg : Gram n r V :=
    frames_gram n D.block source place B J D.block_projection hInj D.block_orthogonal hMin hJ hJJ
  refine ⟨V, hg, (fun c j => frames_left n D.block source place B J c j),
    (fun c j => (hBridge c j).1), ?_⟩
  exact frame_unit_residual n D.block source place D.units N B J hJJ ρ hB

end Papers.LowTotalDegree.BCSHalting.ALTActualClassFrames
