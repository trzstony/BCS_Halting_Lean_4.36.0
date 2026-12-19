module

public import Papers.LowTotalDegree.BCSHalting.PrecisionCoordinateReconstruction
public import Papers.LowTotalDegree.BCSHalting.ALTCoordinateModelChoice
public import Papers.LowTotalDegree.BCSHalting.ALTActualEventualDeletion
public import Papers.LowTotalDegree.BCSHalting.ALTCoordinateQuotient
public import Papers.LowTotalDegree.BCSHalting.ALTTheorem24
import Mathlib.Tactic

/-! Transfer the uniform finite-coordinate estimate to the reconstruction
of the original measured H commutant. The powers are chosen only once. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCoordinateReconstructionTransfer

open Matrix Filter TracialMatrixQuotient TracialDenseBounds TracialHilbertAction
open ALTRankAlgebraData ALTActualGapSmoothing ALTFiniteExpandingPartition ALTTracialTransition
open ALTCoordinateModelChoice ALTActualEventualDeletion ALTCoordinateQuotient ALTCompletedReblock
open ALTActualBadBlockDeletion ALTMatrixSmoothing CenterRankExpectationLimit
open PrecisionCoordinateReconstruction
open scoped Matrix.Norms.Frobenius Topology

def rate (ρ : ℝ) : ℝ := √(128 * ρ ^ 2) + 113 * √ρ + √(64 * ρ ^ 2 + 3 * ρ)

theorem rate_tendsto (Ω : Ultrafilter ℕ) (ρ : ℕ → ℝ) (h : Tendsto ρ Ω (𝓝 0)) :
    Tendsto (fun i => rate (ρ i)) Ω (𝓝 0) := by
  have hC (c : ℝ) : Tendsto (fun i => c * ρ i ^ 2) Ω (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (h.pow 2).const_mul c
  have hL : Tendsto (fun i => 3 * ρ i) Ω (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul 3
  have hA := Real.continuous_sqrt.continuousAt.tendsto.comp (hC 128)
  have hB := Real.continuous_sqrt.continuousAt.tendsto.comp h
  have hD := Real.continuous_sqrt.continuousAt.tendsto.comp ((hC 64).add hL)
  simpa only [rate, Function.comp_def, Real.sqrt_zero, mul_zero, add_zero] using
    (hA.add (hB.const_mul 113)).add hD

def FiniteComparison : Prop :=
  ∀ {d k : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
    (U : k → unitary (Matrix d d ℂ)) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
    (N : ℕ) (ρ : ℝ) (deleted : Finset (Fin D.kept ⊕ Fin D.discarded)),
    gap ≤ 1 → 0 < ρ → ρ ≤ 1 / 65536 → √((1 - gap) ^ N) ≤ ρ ^ 4 →
      (∑ j ∈ deleted, ((D.block j).rank : ℝ)) / Fintype.card d ≤ 64 * ρ ^ 2 →
      (∀ i j, BadEigenvalue U gap edit D N ρ i j → i ∈ deleted ∨ j ∈ deleted) →
      ∃ A : Data (d := d), ∀ X : Matrix d d ℂ, ALTSignedMatrixFamily.Contraction X →
        ‖(transition D.units ^ N) X - expectation A X‖ / √(Fintype.card d) ≤ rate ρ

set_option maxHeartbeats 1100000 in
-- Instantiate the coordinate extent and its varying finite rank algebras.
theorem coordinate_of_finite (hFinite : FiniteComparison) : CoordinateReconstruction := by
  intro k _ _ dim Ω U κ hκ hκ₁ hΩ hdim hGap
  let _ : Nontrivial (L2 dim Ω) := ALTTheorem24.completed_nontrivial dim Ω hdim
  obtain ⟨β, D, hβ, -⟩ := actual_coordinate_lifts dim Ω U κ hκ hκ₁ hΩ hdim hGap
  let gap := κ ^ 2 / 2 ^ (28 : ℕ)
  have hgap : 0 < gap := by dsimp [gap]; positivity
  have hgap₁ : gap ≤ 1 := by
    have hc : κ ^ 2 ≤ 1 := by nlinarith only [hκ₁, hκ, mul_nonneg hκ.le (sub_nonneg.mpr hκ₁)]
    dsimp [gap]
    exact (div_le_one (by positivity)).2 (hc.trans (by norm_num))
  obtain ⟨N, ρ, _, hρ, hPower, hClean⟩ := actual_eventual_deletion_joint dim Ω U gap
    hgap hgap₁ β D hβ κ hκ hκ₁ hΩ hdim hGap
  let V := reblocked dim U gap β D
  have hGood : ∀ᶠ i in (Ω : Filter ℕ), ∃ A, Good dim V N (rate ∘ ρ) i A := by
    filter_upwards [hdim, hClean] with i hi hc
    let _ : Nonempty (Fin (dim i)) := ⟨⟨0, hi⟩⟩
    obtain ⟨hp, hs, hσ, deleted, hLoss, hDel⟩ := hc
    have hl : (∑ j ∈ deleted, (((D i).block j).rank : ℝ)) /
        Fintype.card (Fin (dim i)) ≤ 64 * (ρ i) ^ 2 := by
      simpa only [Fintype.card_fin] using hLoss
    obtain ⟨A, hA⟩ := hFinite (fun g => U g i) gap (β i) (D i) (N i) (ρ i) deleted
      hgap₁ hp hs hσ hl hDel
    refine ⟨A, fun X => ?_⟩
    simpa only [Good, V, reblocked, norm₂, Fintype.card_fin, Function.comp_apply] using hA X.val X.2
  exact model_of_good_coordinates dim Ω U V N (rate ∘ ρ) (rate_tendsto Ω ρ hρ) hGood hPower

end Papers.LowTotalDegree.BCSHalting.ALTCoordinateReconstructionTransfer
