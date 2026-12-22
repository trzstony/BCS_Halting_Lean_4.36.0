module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRRealColumnProjection
public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMeanCovariance
public import Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceGaps
import Mathlib.Tactic

/-! The arbitrary-sign rounding step on the original p.m.p. action.
The exact finite generator maximum bounds distance to an invariant sign. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRRound

open MeasureTheory Filter Set ProbabilityBLRAngle ProbabilityBLRInvariantSigma
open ProbabilityBLRConditionalEvents ProbabilityBLRMaskedSigns ProbabilityBLRCodeSeparation
open ProbabilityBLRMeanCovariance ProbabilityBLRRealColumnProjection
open HilbertSubgroupProjection EJPOneProjection EJPrecisionBounds MatrixSOSKazhdanInputs
open TracialPOneSignRounding BinaryCoordinateStabilizer BinaryBLRRows
open scoped InnerProductSpace symmDiff

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable (n : ℕ) (u : CoordGroup n →* Equiv.Perm X)
variable (hu : ∀ g, MeasurePreserving (u g) μ μ)
local notation "U" => koopman μ u hu

/-- The exact finite generator maximum of the original negative event. -/
def eta (A : Set X) : ℝ :=
  sSup (Set.range fun s : POneLetter (n + 1) =>
    μ.real (A ∆ actEvent u (columnGenerator n s).val A))

omit [IsProbabilityMeasure μ] in
theorem eta_attained (A : Set X) :
    ∃ s : POneLetter (n + 1), eta μ n u A =
      μ.real (A ∆ actEvent u (columnGenerator n s).val A) := by
  let f := fun s : POneLetter (n + 1) => μ.real (A ∆ actEvent u (columnGenerator n s).val A)
  obtain ⟨_, hmax⟩ := (Set.finite_range f).isCompact.exists_isGreatest (Set.range_nonempty _)
  obtain ⟨s, rfl⟩ := hmax.1
  exact ⟨s, hmax.csSup_eq⟩

omit [IsProbabilityMeasure μ] in
theorem eta_nonneg (A : Set X) : 0 ≤ eta μ n u A := by
  obtain ⟨_, hs⟩ := eta_attained μ n u A
  rw [hs]
  exact measureReal_nonneg

private theorem measure_move_le_eta (A : Set X) (s : POneLetter (n + 1)) :
    μ.real (A ∆ actEvent u (columnGenerator n s).val A) ≤ eta μ n u A := by
  unfold eta
  refine le_csSup ?_ (Set.mem_range_self s)
  refine ⟨1, ?_⟩
  rintro x ⟨t, rfl⟩
  exact measureReal_le_one

/-- The spatial version of the elementary sign-rounding inequality. It uses
the actual projected conditional mean, with the original event unchanged. -/
theorem majority_projection_round (H : Subgroup (CoordGroup n)) {A : Set X}
    (hA : MeasurableSet A) :
    μ.real (A ∆ majority μ u H A) ≤
      ‖masked μ MeasurableSet.univ hA - expectation U H (masked μ MeasurableSet.univ hA)‖ ^ 2 := by
  let x := masked μ MeasurableSet.univ hA
  let y := expectation U H x
  let R := majority μ u H A
  have hR := invariantSigma_le μ u H _ (majority_measurable μ u H A)
  have hD := hA.symmDiff hR
  change μ.real (A ∆ R) ≤ ‖x - y‖^2
  rw [← integral_indicator_one hD, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have h₁ := masked_ae μ MeasurableSet.univ hA
  have h₂ := masked_projection_ae μ u hu H (MeasurableSet.univ (m := invariantSigma μ u H)) hA
  rw [Set.indicator_univ] at h₁ h₂
  refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator hD)
    (L2.integrable_inner (x-y) (x-y)) ?_
  filter_upwards [h₁, h₂, Lp.coeFn_sub x y, mean_sign μ u H hA] with z hz₁ hz₂ hz₃ hMean
  change x z = _ at hz₁
  change y z = _ at hz₂
  rw [hz₃, Pi.sub_apply, hz₁, hz₂, Real.inner_apply]
  by_cases hD' : z ∈ A ∆ R
  · rw [Set.indicator_of_mem hD']
    rcases Set.mem_symmDiff.mp hD' with ⟨hza, hzr⟩ | ⟨hzr, hza⟩
    · have h : condProb μ u H A z ≤ 1 / 2 := le_of_not_gt hzr
      rw [signValue_mem A hza, hMean]
      have hneg : 1 ≤ -(-1 - (1 - 2 * condProb μ u H A z)) := by linarith only [h]
      change (1 : ℝ) ≤ _
      simpa only [one_mul, neg_mul_neg] using
        mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hneg
    · have h : 1 / 2 < condProb μ u H A z := hzr
      rw [signValue_notMem A hza, hMean]
      have hpos : 1 ≤ 1 - (1 - 2 * condProb μ u H A z) := by linarith only [h]
      change (1 : ℝ) ≤ _
      simpa only [one_mul] using mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hpos
  · rw [Set.indicator_of_notMem hD']
    exact mul_self_nonneg _

/-- The exact generator maximum pays for invariant rounding with the
manuscript-style rank-only factor. -/
theorem round_column (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)
    {A : Set X} (hA : MeasurableSet A) :
    ∃ R, MeasurableSet[invariantSigma μ u (ColumnZero n)] R ∧
      μ.real (A ∆ R) ≤ 4 * (pOneFactor n : ℝ) ^ 2 * eta μ n u A := by
  let U' := koopman μ u hu
  let H := ColumnZero n
  let x := masked μ MeasurableSet.univ hA
  let R := majority μ u H A
  let δ := 2 * Real.sqrt (eta μ n u A)
  have hη := eta_nonneg μ n u A
  have hGen (s : POneLetter (n + 1)) :
      ‖U' (columnGenerator n s).val x - x‖ ≤ δ := by
    have ht := sign_transport μ u hu (columnGenerator n s).val hA
    change U' (columnGenerator n s).val x = _ at ht
    rw [ht]
    have hSq := square_distance μ (hA.preimage (hu (columnGenerator n s).val⁻¹).measurable) hA
    change ‖_ - x‖ ^ 2 = 4 * μ.real (actEvent u (columnGenerator n s).val A ∆ A) at hSq
    rw [symmDiff_comm] at hSq
    have hB t := measure_move_le_eta μ n u A t
    have hn : ‖masked μ MeasurableSet.univ
        (hA.preimage (hu (columnGenerator n s).val⁻¹).measurable) - x‖ ^ 2 ≤ δ ^ 2 := by
      rw [hSq]
      dsimp [δ]
      rw [mul_pow, Real.sq_sqrt hη]
      nlinarith only [hB s]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hn
  have hcol := fixed_column_real μ n u hu x δ (by positivity) hGen
  refine ⟨R, majority_measurable μ u H A, (majority_projection_round μ n u hu H hA).trans ?_⟩
  calc
    _ ≤ ((pOneFactor n : ℝ) * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcol 2
    _ = _ := by
      dsimp [δ]
      rw [mul_pow, mul_pow, Real.sq_sqrt hη]
      ring

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRRound
