module

public import Papers.LowTotalDegree.BCSHalting.WeightedActualPartition
public import Papers.LowTotalDegree.BCSHalting.WeightedPartitionScalars
import Mathlib.Tactic

/-! The manuscript states its gap against E_D, on bounded classes.
E_D here has its exact L² meaning: the orthogonal projection onto the
closed span of those classes. The stated gap identifies that span with
the entire Hilbert fixed kernel, so the actual smoothing result applies. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Filter Finset UniformSpace ContinuousLinearMap
open WeightedPartitionVarianceSum WeightedPartitionFixed WeightedAlmostErgodic
open WeightedCutIteration WeightedCutGlobal WeightedCutBoundary
open scoped BigOperators Topology InnerProductSpace

variable {X : ℕ → Type} [∀ i, Fintype (X i)]
variable (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
variable (hPos : ∀ i x, 0 < μ i x) (hSum : ∀ i, ∑ x, μ i x = 1) (ω : Ultrafilter ℕ)

def invariantHilbertSubspace : Submodule ℂ (L2 μ hW.mass_nonneg hSum ω) :=
  (Submodule.span ℂ {a | ∃ f : BoundedSeq X, EnergyNull w ω f ∧
    completeClass μ hW.mass_nonneg hSum ω f = a}).topologicalClosure

instance invariantHilbert_completeSpace :
    CompleteSpace (invariantHilbertSubspace μ w hW hSum ω) :=
  (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

def invariantProjection :
    L2 μ hW.mass_nonneg hSum ω →L[ℂ] L2 μ hW.mass_nonneg hSum ω :=
  (invariantHilbertSubspace μ w hW hSum ω).starProjection

theorem completedWalk_fixes_energyNull (f : BoundedSeq X) (hE : EnergyNull w ω f) :
    completedWalk μ w hW hPos hSum ω (completeClass μ hW.mass_nonneg hSum ω f) =
      completeClass μ hW.mass_nonneg hSum ω f := by
  have hf := (mem_invariantAlgebra_iff μ w hW ω f).2 hE
  have he := (mem_invariantAlgebra_iff_fixed μ w hW hPos ω hSum _).1 hf
  change mkClass μ hW.mass_nonneg ω (walkSeq μ w hW hPos f) =
    mkClass μ hW.mass_nonneg ω f at he
  rw [completedWalk_class]
  exact congrArg (fun a : Dense μ hW.mass_nonneg hSum ω => Completion.coe' a) he

theorem invariantHilbert_le_fixed :
    invariantHilbertSubspace μ w hW hSum ω ≤ (completedWalk μ w hW hPos hSum ω - 1).ker := by
  unfold invariantHilbertSubspace
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (isClosed_ker _)
  rintro a ⟨f, hf, rfl⟩
  change completedWalk μ w hW hPos hSum ω (completeClass μ hW.mass_nonneg hSum ω f) -
    completeClass μ hW.mass_nonneg hSum ω f = 0
  exact sub_eq_zero.mpr (completedWalk_fixes_energyNull μ w hW hPos hSum ω f hf)

/-- The spectral gap on the manuscript's bounded tracial algebra extends by
continuity to the actual Hilbert completion. -/
theorem bounded_invariant_gap_extend (κ : ℝ)
    (hGap : ∀ f : BoundedSeq X,
      let x := completeClass μ hW.mass_nonneg hSum ω f
      κ * ‖x - invariantProjection μ w hW hSum ω x‖ ^ 2 ≤
        (1 - completedWalk μ w hW hPos hSum ω).reApplyInnerSelf x) :
    ∀ x, κ * ‖x - invariantProjection μ w hW hSum ω x‖ ^ 2 ≤
      (1 - completedWalk μ w hW hPos hSum ω).reApplyInnerSelf x := by
  intro x
  let P := invariantProjection μ w hW hSum ω
  let L := completedWalk μ w hW hPos hSum ω
  have hD : Continuous (fun a => κ * ‖a - P a‖ ^ 2) :=
    ((continuous_id.sub P.continuous).norm.pow 2).const_mul κ
  have hE : Continuous (fun a => (1 - L).reApplyInnerSelf a) := by
    change Continuous (fun a => Complex.re ⟪(1 - L) a, a⟫_ℂ)
    exact Complex.continuous_re.comp (((1 - L).continuous).inner continuous_id)
  refine Completion.induction_on x (isClosed_le hD hE) ?_
  intro a
  induction a using Quotient.inductionOn' with
  | _ f => exact hGap f

/-- Under the stated positive gap, no additional fixed vectors appear in
the Hilbert completion outside the closure of the bounded fixed algebra. -/
theorem invariantProjection_eq_fixed_of_gap (κ : ℝ) (hκ : 0 < κ)
    (hGap : ∀ x, κ * ‖x - invariantProjection μ w hW hSum ω x‖ ^ 2 ≤
      (1 - completedWalk μ w hW hPos hSum ω).reApplyInnerSelf x) :
    invariantProjection μ w hW hSum ω = fixedProjection (completedWalk μ w hW hPos hSum ω) := by
  let L := completedWalk μ w hW hPos hSum ω
  let D := invariantHilbertSubspace μ w hW hSum ω
  have hEq : D = (L - 1).ker := by
    apply le_antisymm (invariantHilbert_le_fixed μ w hW hPos hSum ω)
    intro x hx
    change L x - x = 0 at hx
    have hf : L x = x := sub_eq_zero.mp hx
    have he : (1 - L).reApplyInnerSelf x = 0 := by
      change Complex.re ⟪x - L x, x⟫_ℂ = 0
      rw [hf, sub_self, inner_zero_left]
      rfl
    have hh := hGap x
    change κ * ‖x - D.starProjection x‖ ^ 2 ≤ (1 - L).reApplyInnerSelf x at hh
    rw [he] at hh
    have hn : ‖x - D.starProjection x‖ = 0 := by
      have hs : ‖x - D.starProjection x‖ ^ 2 ≤ 0 := by
        by_contra! hpos
        exact (not_lt_of_ge hh) (mul_pos hκ hpos)
      nlinarith only [hs, norm_nonneg (x - D.starProjection x)]
    exact D.starProjection_eq_self_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  ext x
  change D.starProjection x = (L - 1).ker.starProjection x
  apply Eq.symm
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [← hEq]
    exact D.starProjection_apply_mem x
  · rw [← hEq]
    exact Submodule.sub_starProjection_mem_orthogonal (K := D) x

variable [∀ i, DecidableEq (X i)]

/-- The exact expanding partition and bounded algebra equality from the
manuscript's gap stated against the L² closure of its bounded fixed algebra. -/
theorem partition_of_invariant_gap (hω : Tendsto id (ω : Filter ℕ) atTop)
    (hLazy : ∀ i x, μ i x / 2 ≤ w i x x) (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hGap : ∀ f : BoundedSeq X,
      let x := completeClass μ hW.mass_nonneg hSum ω f
      κ * ‖x - invariantProjection μ w hW hSum ω x‖ ^ 2 ≤
        (1 - completedWalk μ w hW hPos hSum ω).reApplyInnerSelf x) :
    ∃ (blocks : ∀ i, List (Finset (X i)))
      (l : ∀ i, X i → Option (Fin (blocks i).length)),
      Tendsto (fun i => cutMass (μ i) (bits (l i) none)) ω (𝓝 0) ∧
      (∀ i j, j ≠ none →
        Expands (μ i) (fun A => boundary (w i) (cutBits A)) (κ / 64) (fiber (l i) j)) ∧
      Tendsto (boundarySum w l) ω (𝓝 0) ∧
      invariantAlgebra μ w hW ω = blockAlgebra μ hW.mass_nonneg ω l ∧
      Tendsto (fun i => ∑ j, cutMass (μ i) (bits (l i) j) *
        (boundary (w i) (bits (l i) j) / cutMass (μ i) (bits (l i) j))) ω (𝓝 0) := by
  have hGap' := bounded_invariant_gap_extend μ w hW hPos hSum ω κ hGap
  rw [invariantProjection_eq_fixed_of_gap μ w hW hPos hSum ω κ hκ hGap'] at hGap'
  obtain ⟨blocks, l, hEx, hExp, hBd, hEq⟩ :=
    partition_of_actual_gap μ w hW hPos hSum ω hω hLazy κ hκ hκ₁ hGap'
  exact ⟨blocks, l, hEx, hExp, hBd, hEq, tendsto_weighted_relative_boundary μ w hW l ω hBd⟩

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
