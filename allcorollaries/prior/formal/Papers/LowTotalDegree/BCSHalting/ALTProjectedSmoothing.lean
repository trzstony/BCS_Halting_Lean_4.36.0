module

public import Papers.LowTotalDegree.BCSHalting.ALTSmoothingControl
import Mathlib.Tactic

/-! The increasing coordinate smoothing powers induce precisely the
completed invariant projection. The two residual estimates then transfer
from the bounded tracial quotient to uniform matrix error slacks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTProjectedSmoothing

open Filter Set Matrix
open TracialMatrixQuotient TracialDenseBounds TracialHilbertAction
open ALTTracialTransition ALTTracialEnergy ALTDiagonalPowers ALTContractionLift
open ALTMatrixSmoothing ALTNormalizedCoarea ALTUniformSmoothing ALTSmoothingControl
open ALTBadCornerBudgets ALTEnergyVectors
open scoped Matrix.Norms.Frobenius Topology

variable {k : Type} [Fintype k] [Nonempty k]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

theorem dense_variablePower_eq_projection
    (U : k → Units dim) (P : L2 dim Ω →L[ℂ] L2 dim Ω) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hRate : ∀ j, 1 ≤ j → ‖completedTransition dim Ω U ^ j - P‖ ≤ r ^ j)
    (d : ℕ → ℕ) (hD : Tendsto d Ω atTop)
    (hGood : ∀ i j, 1 ≤ j → j ≤ d i → ∀ X : Test dim i,
      powerDiff dim U i j (d i) X ≤ r ^ j + 1 / ((d i : ℝ) + 1))
    (X : (i : ℕ) → Test dim i) :
    dense dim Ω (variablePower dim U d (boundedLift dim X)) =
      P (dense dim Ω (boundedLift dim X)) := by
  let Y := boundedLift dim X
  let Z := variablePower dim U d Y
  let T := completedTransition dim Ω U
  have hDecay : Tendsto (fun i => (1 : ℝ) / ((d i : ℝ) + 1)) Ω (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hD
  have hClose (j : ℕ) (hj : 1 ≤ j) :
      ‖(T ^ j) (dense dim Ω Y) - dense dim Ω Z‖ ≤ r ^ j := by
    have hLimit : Tendsto (fun i => powerDiff dim U i j (d i) (X i)) Ω
        (𝓝 ‖(T ^ j) (dense dim Ω Y) - dense dim Ω Z‖) := by
      have he (i : ℕ) : ((sequenceTransition dim U ^ j) Y).val i =
          (transition (fun g => U g i) ^ j) (X i).1 := evaluate_transition_power dim U j i Y
      change Tendsto (fun i => norm₂ dim i ((transition (fun g => U g i) ^ j) (X i).1 -
        (Z.val i))) Ω (𝓝 ‖(T ^ j) (dense dim Ω Y) - dense dim Ω Z‖)
      simpa only [he, dense_transition_power] using
        dense_dist_limit dim Ω ((sequenceTransition dim U ^ j) Y) Z
    have hRhs : Tendsto (fun i => r ^ j + 1 / ((d i : ℝ) + 1)) Ω (𝓝 (r ^ j)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := r ^ j)).add hDecay
    exact le_of_tendsto_of_tendsto hLimit hRhs ((tendsto_atTop.mp hD j).mono
      (fun i hi => hGood i j hj hi (X i)))
  have hNear (j : ℕ) (hj : 1 ≤ j) :
      ‖(T ^ j) (dense dim Ω Y) - P (dense dim Ω Y)‖ ≤ r ^ j := by
    have hN := (T ^ j - P).le_opNorm (dense dim Ω Y)
    rw [sub_apply] at hN
    exact hN.trans ((mul_le_mul (hRate j hj) (lifted_test_norm_le dim Ω X)
      (norm_nonneg _) (pow_nonneg hr0 _)).trans_eq (mul_one _))
  have hTotal (j : ℕ) (hj : 1 ≤ j) :
      ‖dense dim Ω Z - P (dense dim Ω Y)‖ ≤ 2 * r ^ j := by
    calc
      _ ≤ ‖dense dim Ω Z - (T ^ j) (dense dim Ω Y)‖ +
          ‖(T ^ j) (dense dim Ω Y) - P (dense dim Ω Y)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ r ^ j + r ^ j := by
        rw [norm_sub_rev (dense dim Ω Z)]
        exact add_le_add (hClose j hj) (hNear j hj)
      _ = _ := by ring
  have hR : Tendsto (fun j : ℕ => 2 * r ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul 2
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds hR (eventually_atTop.mpr ⟨1, hTotal⟩)))

theorem power_controlError_tendsto
    (U : k → Units dim) (P : L2 dim Ω →L[ℂ] L2 dim Ω) (κ : ℝ) (hκ : 0 < κ)
    (hGap : ∀ x, κ * ‖x - P x‖ ^ 2 ≤ completedEnergy dim Ω U x)
    (hFix : ∀ x, completedEnergy dim Ω U (P x) = 0)
    (d : ℕ → ℕ) (X : (i : ℕ) → Test dim i)
    (hInduces : dense dim Ω (variablePower dim U d (boundedLift dim X)) =
      P (dense dim Ω (boundedLift dim X))) :
    Tendsto (fun i => controlError (fun g => U g i) (transition (fun g => U g i) ^ d i) κ (X i).1)
      Ω (𝓝 0) := by
  let Y := boundedLift dim X
  let Z := variablePower dim U d Y
  let x := dense dim Ω Y
  have hInd : dense dim Ω Z = P x := hInduces
  let F (i : ℕ) := transition (fun g => U g i) ^ d i
  have hR : Tendsto (fun i => ‖residualVec (F i) (Y.val i)‖) Ω (𝓝 ‖P x - x‖) := by
    have h := dense_dist_limit dim Ω Z Y
    rw [hInd] at h
    simp_rw [residualVec_norm dim]
    exact h
  have hNorm (w : L2 dim Ω) : ‖P w - w‖ ≤ √(completedEnergy dim Ω U w / κ) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hκ, norm_sub_rev (P w), mul_comm]
    exact hGap w
  have hE : Tendsto (fun i => ‖gapEnergyVec (fun g => U g i) κ (Y.val i)‖) Ω
      (𝓝 √(completedEnergy dim Ω U x / κ)) := by
    simp_rw [gapEnergyVec_norm _ _ hκ.le]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      ((energy_norm_limit dim Ω U Y).div_const κ)
  have hZ : Tendsto (fun i => ‖energyVec (fun g => U g i) (F i (Y.val i))‖) Ω (𝓝 0) := by
    have h := energy_norm_limit dim Ω U Z
    rw [hInd, hFix] at h
    simp_rw [energyVec_norm]
    change Tendsto (fun i => √(normalizedEnergy (fun g => U g i) (Z.val i))) Ω (𝓝 0)
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h
  have hMax := (hR.sub hE).max hZ
  have he : max (‖P x - x‖ - √(completedEnergy dim Ω U x / κ)) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr (hNorm x))
  rw [he] at hMax
  exact hMax

theorem exists_coordinate_controls
    (U : k → Units dim) (P : L2 dim Ω →L[ℂ] L2 dim Ω) (κ r : ℝ) (hκ : 0 < κ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hΩ : (↑Ω : Filter ℕ) ≤ atTop)
    (hPair : ∀ j l, 1 ≤ j → j ≤ l →
      ‖completedTransition dim Ω U ^ j - completedTransition dim Ω U ^ l‖ ≤ r ^ j)
    (hRate : ∀ j, 1 ≤ j → ‖completedTransition dim Ω U ^ j - P‖ ≤ r ^ j)
    (hGap : ∀ x, κ * ‖x - P x‖ ^ 2 ≤ completedEnergy dim Ω U x)
    (hFix : ∀ x, completedEnergy dim Ω U (P x) = 0) :
    ∃ d : ℕ → ℕ, ∃ β : ℕ → ℝ, Tendsto d Ω atTop ∧
      Tendsto β Ω (𝓝 0) ∧ (∀ i, 0 ≤ β i) ∧
      ∀ i, UniformControls (fun g => U g i) (transition (fun g => U g i) ^ d i) κ (β i) := by
  obtain ⟨d, hd, hGood⟩ := exists_powers_depth dim Ω U hΩ r hr0 hPair
  obtain ⟨β, hβ, hβ0, hβGood⟩ := exists_uniform_controls dim (↑Ω : Filter ℕ)
    (fun i g => U g i) (fun i => transition (fun g => U g i) ^ d i) κ
    (fun i => ⟨2, fun _ ⟨X, hX⟩ => hX ▸ power_controlError_le_two dim U (d i) i κ X⟩)
    (fun X => power_controlError_tendsto dim Ω U P κ hκ hGap hFix d X
      (dense_variablePower_eq_projection dim Ω U P r hr0 hr1 hRate d hd hGood X))
  exact ⟨d, β, hd, hβ, hβ0, hβGood⟩

end Papers.LowTotalDegree.BCSHalting.ALTProjectedSmoothing
