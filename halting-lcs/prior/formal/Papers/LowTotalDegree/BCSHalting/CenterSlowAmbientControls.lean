module
public import Papers.LowTotalDegree.BCSHalting.CenterSmoothingDepth
import Mathlib.Tactic

/-! The actual spectral smoothing estimates are stable under slowing the
diagonal to pay the center-compression error. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterSlowAmbientControls
open Filter Set Matrix TracialMatrixQuotient TracialHilbertAction
open ALTLazyOperatorBridge HilbertFixedProjection
open ALTTracialTransition ALTTracialEnergy ALTDiagonalPowers ALTContractionLift
open ALTMatrixSmoothing ALTActualGapSmoothing ALTProjectedSmoothing ALTUniformSmoothing
open ALTBadCornerBudgets ALTSmoothingControl CenterSmoothingDepth
open scoped Matrix.Norms.Frobenius Topology

variable {S : Type} [Fintype S] [Nonempty S]

theorem exists_slow_controls (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
    [NormOneClass (Op dim Ω)]
    (U : S → ALTTracialTransition.Units dim) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hg : ∀ x ∈ (fixedSubspace (isoFamily dim Ω U))ᗮ,
      κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x)
    (e : ℕ → ℝ) (he₀ : ∀ i, 0 ≤ e i) (he : Tendsto e Ω (𝓝 0)) :
    ∃ (d : ℕ → ℕ) (β : ℕ → ℝ),
      Tendsto d Ω atTop ∧ Tendsto β Ω (𝓝 0) ∧ (∀ i, 0 ≤ β i) ∧
      Tendsto (fun i => (d i : ℝ) * e i) Ω (𝓝 0) ∧
      ∀ i, UniformControls (fun g => U g i)
        (transition (fun g => U g i) ^ d i) κ (β i) := by
  let P := familyProjection dim Ω U
  let r : ℝ := 1 - κ
  have hr0 : 0 ≤ r := sub_nonneg.mpr hκ1
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hgap := whole_gap_of_complement dim Ω U κ hg
  obtain ⟨hPair, hRate⟩ := projections_rate dim Ω U κ hκ0.le hκ1 hgap
  obtain ⟨d₀, hd₀, _, hGood⟩ := SmoothingDiagonal.exists_depth (Ω : Filter ℕ)
    (tendsto_id.mono_left hΩ) (powerSup dim U) r
    (fun j k hj hjk ε hε => fixed_comparison_eventually dim Ω U j k _ ε
      (pow_nonneg hr0 _) hε (hPair j k hj hjk))
  obtain ⟨d, hd, hle, hcost⟩ := exists_slow_depth (Ω : Filter ℕ) d₀ hd₀ e he₀ he
  have hGood' (i j : ℕ) (hj : 1 ≤ j) (hjd : j ≤ d i) (X : Test dim i) :
      powerDiff dim U i j (d i) X ≤ r ^ j + 1 / ((d i : ℝ) + 1) := by
    have h := (power_le_powerSup dim U i j (d i) X).trans (hGood i j (d i) hj hjd (hle i))
    refine h.trans (add_le_add_right ?_ _)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (hle i))
  obtain ⟨β, hβ, hβ0, hβGood⟩ := exists_uniform_controls dim (Ω : Filter ℕ)
    (fun i g => U g i) (fun i => transition (fun g => U g i) ^ d i) κ
    (fun i => ⟨2, fun _ ⟨X, hX⟩ => hX ▸ power_controlError_le_two dim U (d i) i κ X⟩)
    (fun X => power_controlError_tendsto dim Ω U P κ hκ0 hgap
      (energy_projection_zero dim Ω U) d X
      (dense_variablePower_eq_projection dim Ω U P r hr0 hr1 hRate d hd hGood' X))
  exact ⟨d, β, hd, hβ, hβ0, hcost, hβGood⟩

end Papers.LowTotalDegree.BCSHalting.CenterSlowAmbientControls
