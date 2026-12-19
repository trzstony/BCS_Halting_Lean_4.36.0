module

public import Papers.LowTotalDegree.BCSHalting.WeightedSmoothingRealization
public import Papers.LowTotalDegree.BCSHalting.WeightedCompletedLaziness
public import Papers.LowTotalDegree.BCSHalting.WeightedPartitionComplex
public import Papers.LowTotalDegree.BCSHalting.WeightedSmoothingSequence
import Mathlib.Tactic

/-! The genuine weighted Markov completion supplies the finite partition
and identifies its bounded fixed algebra, given the manuscript spectral gap. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Filter Finset UniformSpace ContinuousLinearMap
open WeightedUniformSmoothing WeightedPowerDiagonal WeightedCutHilbert WeightedCutIteration
open WeightedPartitionFixed WeightedPartitionVarianceSum WeightedCutBoundary WeightedCutGlobal
open WeightedCutGreedy WeightedAlmostErgodic
open scoped BigOperators Topology InnerProductSpace

section Projection

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonal projection onto the true Hilbert fixed subspace. -/
def fixedProjection (L : H →L[ℂ] H) : H →L[ℂ] H :=
  (L - 1).ker.starProjection

theorem fixedProjection_isStarProjection (L : H →L[ℂ] H) :
    IsStarProjection (fixedProjection L) := isStarProjection_starProjection

theorem fixedProjection_mul (L : H →L[ℂ] H) :
    L * fixedProjection L = fixedProjection L := by
  ext x
  change L (fixedProjection L x) = fixedProjection L x
  have h := (L - 1).ker.starProjection_apply_mem x
  change (L - 1) (fixedProjection L x) = 0 at h
  apply sub_eq_zero.mp
  exact h

theorem mul_fixedProjection (L : H →L[ℂ] H) (hL : IsSelfAdjoint L) :
    fixedProjection L * L = fixedProjection L := by
  have hP : star (fixedProjection L) = fixedProjection L :=
    (fixedProjection_isStarProjection L).isSelfAdjoint
  have hL' : star L = L := hL
  simpa only [star_mul, hP, hL'] using congrArg star (fixedProjection_mul L)

end Projection

variable {X : ℕ → Type} [∀ i, Fintype (X i)]
variable (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
variable (hPos : ∀ i x, 0 < μ i x) (hSum : ∀ i, ∑ x, μ i x = 1) (ω : Ultrafilter ℕ)

theorem weightedL2_nontrivial : Nontrivial (L2 μ hW.mass_nonneg hSum ω) := by
  have h1 (i : ℕ) : massSq (μ i) ((1 : BoundedSeq X).val i) = 1 := by
    change ∑ x, μ i x * ‖(1 : ℂ)‖ ^ 2 = 1
    simp only [norm_one, one_pow, mul_one, hSum]
  have hn := (norm_completeClass_limit μ hW.mass_nonneg hSum ω (1 : BoundedSeq X)).congr'
    (Eventually.of_forall fun i => congrArg Real.sqrt (h1 i))
  simp only [Real.sqrt_one] at hn
  have he := tendsto_nhds_unique hn (tendsto_const_nhds (x := (1 : ℝ)))
  refine ⟨completeClass μ hW.mass_nonneg hSum ω 1, 0, fun h => ?_⟩
  rw [h, norm_zero] at he
  exact zero_ne_one he

include hW in
theorem realWalk_nonneg (i : ℕ) (f : X i → ℝ) (hf : ∀ x, 0 ≤ f x) (x : X i) :
    0 ≤ realWalk μ w i f x :=
  sum_nonneg fun y _ =>
    mul_nonneg (transition_nonneg _ _ (hW.mass_nonneg i) (hW.edge_nonneg i) x y) (hf y)

include hW hPos in
theorem realWalk_preserves_mass (i : ℕ) (f : X i → ℝ) :
    (∑ x, μ i x * realWalk μ w i f x) = ∑ x, μ i x * f x := by
  change (∑ x, μ i x * ∑ y, transition (μ i) (w i) x y * f y) = _
  rw [sum_transition_mul (μ i) (w i) (fun _ y => f y) (hPos i), sum_comm]
  simp only [← hW.symmetric i, ← sum_mul, hW.row_sum]

include hW in
theorem realWalk_pow_nonneg (i d : ℕ) (f : X i → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ (realWalk μ w i ^ d) f x := by
  induction d with
  | zero => exact hf
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact realWalk_nonneg μ w hW i _ ih

include hW hPos in
theorem realWalk_pow_preserves_mass (i d : ℕ) (f : X i → ℝ) :
    (∑ x, μ i x * (realWalk μ w i ^ d) f x) = ∑ x, μ i x * f x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp_rw [pow_succ', mul_apply_eq_comp]
    exact (realWalk_preserves_mass μ w hW hPos i _).trans ih

theorem measureVector_le_of_abs {Y : Type} [Fintype Y] (ν : Y → ℝ) (g : Y → ℝ) (K : ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hs : ∑ x, ν x = 1) (hK : 0 ≤ K) (hg : ∀ x, |g x| ≤ K) :
    ‖measureVector ν g‖ ≤ K := by
  apply (sq_le_sq₀ (norm_nonneg _) hK).1
  rw [measureVector_norm_sq ν g hν]
  calc
    _ ≤ ∑ x, ν x * K ^ 2 := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hν x)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
    _ = _ := by rw [← sum_mul, hs, one_mul]

include hW hPos hSum in
theorem powerDistance_bdd (i j k : ℕ) :
    BddAbove (Set.range (powerDistance μ (realWalk μ w) i j k)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨f, rfl⟩
  apply measureVector_le_of_abs (μ i) _ 2 (hW.mass_nonneg i) (hSum i) (by norm_num)
  intro x
  have hj := realWalk_power_bound μ w hW hPos i j f x
  have hk := realWalk_power_bound μ w hW hPos i k f x
  exact (abs_sub _ _).trans (by linarith only [hj, hk])

include hW hPos hSum in
theorem slack_bdd (hLazy : ∀ i x, μ i x / 2 ≤ w i x x) (κ : ℝ) (d : ℕ → ℕ) (i : ℕ) :
    BddAbove (Set.range (slack w μ (fun j => realWalk μ w j ^ d j) κ i)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨f, rfl⟩
  let g := (realWalk μ w i ^ d i) f.val
  have hg x : |g x| ≤ 1 := realWalk_power_bound μ w hW hPos i (d i) f x
  have hdist : ‖measureVector (μ i) (f.val - g)‖ ≤ 2 := by
    apply measureVector_le_of_abs (μ i) _ 2 (hW.mass_nonneg i) (hSum i) (by norm_num)
    intro x
    exact (abs_sub _ _).trans (by linarith [f.property x, hg x])
  have hm := measureVector_le_of_abs (μ i) g 1 (hW.mass_nonneg i) (hSum i) zero_le_one hg
  have he := dirichletSq_le_massSq_of_lazy (μ i) (w i) (fun x => (g x : ℂ))
    (hW.edge_nonneg i) (hW.symmetric i) (hW.row_sum i) (hLazy i)
  rw [finite_energy_ofReal (μ := μ) (w := w) hW i g,
    complex_massSq_real (μ i) (hW.mass_nonneg i)] at he
  have he' := ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 he).trans hm
  exact max_le (sub_le_self _ (norm_nonneg _) |>.trans hdist) (he'.trans (by norm_num))

variable [∀ i, DecidableEq (X i)]

/-- The manuscript partition, obtained from the spectral gap of the
actual weighted walk on its true completed fixed subspace. -/
theorem partition_of_actual_gap (hω : Tendsto id (ω : Filter ℕ) atTop)
    (hLazy : ∀ i x, μ i x / 2 ≤ w i x x) (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hGap : ∀ x,
      κ * ‖x - fixedProjection (completedWalk μ w hW hPos hSum ω) x‖ ^ 2 ≤
        (1 - completedWalk μ w hW hPos hSum ω).reApplyInnerSelf x) :
    ∃ (blocks : ∀ i, List (Finset (X i)))
      (l : ∀ i, X i → Option (Fin (blocks i).length)),
      Tendsto (fun i => cutMass (μ i) (bits (l i) none)) ω (𝓝 0) ∧
      (∀ i j, j ≠ none →
        Expands (μ i) (fun A => boundary (w i) (cutBits A)) (κ / 64) (fiber (l i) j)) ∧
      Tendsto (boundarySum w l) ω (𝓝 0) ∧
      invariantAlgebra μ w hW ω = blockAlgebra μ hW.mass_nonneg ω l := by
  let := weightedL2_nontrivial μ w hW hSum ω
  let L := completedWalk μ w hW hPos hSum ω
  let P := fixedProjection L
  have hL : 0 ≤ L := completedWalk_nonneg_of_lazy μ w hW hPos hSum ω hLazy
  obtain ⟨d, β, _, hβ, hβ₀, hn, hs⟩ :=
    WeightedCompletedSmoothing.exists_controls ω hω w μ
      (realWalk μ w) (realWalk_power_bound μ w hW hPos) L P
      (actualRealization μ w hW hPos hSum ω) hL (fixedProjection_isStarProjection L)
      (fixedProjection_mul L) (mul_fixedProjection L (nonneg_iff_isPositive.mp hL).isSelfAdjoint)
      κ hκ hκ₁.le hGap
      (powerDistance_bdd μ w hW hPos hSum) (slack_bdd μ w hW hPos hSum hLazy κ)
  obtain ⟨R, blocks, l, hR, hNone, hSome, hExp, hBd⟩ :=
    WeightedSmoothingSequence.partition_sequence ω hω w μ hW.edge_nonneg hW.mass_nonneg
      hW.symmetric hW.row_sum hSum hκ β hβ hβ₀ (fun i => realWalk μ w i ^ d i)
      (fun i => realWalk_pow_nonneg μ w hW i (d i))
      (fun i => realWalk_pow_preserves_mass μ w hW hPos i (d i))
      (fun i f hf => hn i ⟨f, hf⟩) (fun i f hf => hs i ⟨f, hf⟩)
  have hR' : Tendsto (fun i => cutMass (μ i) (bits (l i) none)) ω (𝓝 0) := by
    exact hR.congr' (Eventually.of_forall fun i => by
      change mass (μ i) (R i) = cutMass (μ i) (bits (l i) none)
      rw [cutMass_bits]
      congr 1
      ext x
      simpa only [fiber, mem_filter, mem_univ, true_and] using (hNone i x).symm)
  have hExp' (i : ℕ) (j : Option (Fin (blocks i).length)) (hj : j ≠ none) :
      Expands (μ i) (fun A => boundary (w i) (cutBits A)) (κ / 64) (fiber (l i) j) := by
    cases j with
    | none => contradiction
    | some j =>
      have he : fiber (l i) (some j) = (blocks i).get j := by
        ext x
        simpa only [fiber, mem_filter, mem_univ, true_and] using hSome i x j
      rw [he]
      exact hExp i j
  exact ⟨blocks, l, hR', hExp', hBd,
    invariantAlgebra_eq_blockAlgebra μ w hW hSum ω l (fun _ => none) (κ / 64)
      (by positivity) hExp' hR' hBd⟩

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
