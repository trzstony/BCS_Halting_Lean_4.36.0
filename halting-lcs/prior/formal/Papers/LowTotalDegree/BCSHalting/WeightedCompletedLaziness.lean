module

public import Papers.LowTotalDegree.BCSHalting.WeightedInvariantCompletedWalk
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

/-! Holding probabilities at least one half make the actual completed
weighted walk positive, with no further analytic hypothesis. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Filter Finset UniformSpace ContinuousLinearMap
open scoped BigOperators Topology InnerProductSpace

variable {Y : Type} [Fintype Y]

/-- Diagonal weights do not affect the energy. Laziness bounds each remaining
row by half its original probability mass. -/
theorem dirichletSq_le_massSq_of_lazy (μ : Y → ℝ) (w : Y → Y → ℝ) (f : Y → ℂ)
    (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (hr : ∀ x, ∑ y, w x y = μ x) (hl : ∀ x, μ x / 2 ≤ w x x) :
    dirichletSq w f ≤ massSq μ f := by
  classical
  let u (x y : Y) := w x y - if x = y then w x x else 0
  have hu (x y : Y) : 0 ≤ u x y := by
    by_cases h : x = y
    · subst y; simp [u]
    · simpa [u, h] using hw x y
  have huSymm (x y : Y) : u x y = u y x := by
    by_cases h : x = y
    · subst y; rfl
    · simp [u, h, Ne.symm h, hs x y]
  have huRow (x : Y) : ∑ y, u x y = μ x - w x x := by
    simp [u, sum_sub_distrib, sum_ite_eq, hr]
  have huEnergy : dirichletSq w f = dirichletSq u f := by
    unfold dirichletSq
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : x = y
    · subst y; simp
    · simp [u, h]
  rw [huEnergy]
  calc
    _ ≤ 2 * massSq (fun x => μ x - w x x) f :=
      dirichletSq_le_massSq _ _ _ hu huSymm huRow
    _ ≤ _ := by
      simp only [massSq, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hl x]) (sq_nonneg _)

/-- The actual coordinate energy polarization is symmetric for a reversible row. -/
theorem reversible_inner_trace (μ : Y → ℝ) (w : Y → Y → ℝ) (f g : Y → ℂ)
    (hμ : ∀ x, 0 < μ x) (hs : ∀ x y, w x y = w y x) :
    weightedTrace μ (star f * rowAverage μ w g) =
      weightedTrace μ (star (rowAverage μ w f) * g) := by
  have expand (a b : Y → ℂ) : weightedTrace μ (star a * rowAverage μ w b) =
      ∑ x, ∑ y, (w x y : ℂ) * (star (a x) * b y) := by
    unfold weightedTrace
    refine sum_congr rfl fun x _ => ?_
    change (μ x : ℂ) * (star (a x) * ∑ y, (transition μ w x y : ℂ) * b y) = _
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [transition, Complex.ofReal_div]
    have hN : (μ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ x).ne'
    field_simp
  have hStar : star (star g * rowAverage μ w f) = star (rowAverage μ w f) * g := by
    rw [star_mul, star_star]
  rw [← hStar, weightedTrace_star, expand, expand, star_sum]
  have hR (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp_rw [star_sum, star_mul, star_star, hR]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs y x]; ring

theorem weightedTrace_walk_nonneg (μ : Y → ℝ) (w : Y → Y → ℝ) (f : Y → ℂ)
    (hμ : ∀ x, 0 < μ x) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (hr : ∀ x, ∑ y, w x y = μ x)
    (hl : ∀ x, μ x / 2 ≤ w x x) :
    0 ≤ (weightedTrace μ (star (rowAverage μ w f) * f)).re := by
  rw [← reversible_inner_trace μ w f f hμ hs]
  have h := dirichletSq_le_massSq_of_lazy μ w f hw hs hr hl
  rw [dirichletSq_trace μ w f hμ hr hs, mul_sub, weightedTrace_sub, Complex.sub_re,
    weightedTrace_gram] at h
  linarith only [h]

variable {X : ℕ → Type} [∀ i, Fintype (X i)]
variable (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
variable (hPos : ∀ i x, 0 < μ i x) (hSum : ∀ i, ∑ x, μ i x = 1) (ω : Ultrafilter ℕ)

theorem completedWalk_contracts (a : L2 μ hW.mass_nonneg hSum ω) :
    ‖completedWalk μ w hW hPos hSum ω a‖ ≤ ‖a‖ := by
  refine Completion.induction_on a
    (isClosed_le (completedWalk μ w hW hPos hSum ω).continuous.norm continuous_norm) ?_
  intro b
  change ‖(denseWalk μ w hW hPos hSum ω).completion (Completion.coe' b)‖ ≤
    ‖Completion.coe' b‖
  rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
  exact denseWalk_norm_le μ w hW hPos hSum ω b

theorem completedWalk_nonneg_of_lazy (hLazy : ∀ i x, μ i x / 2 ≤ w i x x) :
    0 ≤ completedWalk μ w hW hPos hSum ω := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro a
  let F := fun v : L2 μ hW.mass_nonneg hSum ω =>
    ⟪completedWalk μ w hW hPos hSum ω v, v⟫_ℂ
  have hF : Continuous F :=
    (completedWalk μ w hW hPos hSum ω).continuous.inner continuous_id
  change ((F a).re : ℂ) = F a ∧ 0 ≤ (F a).re
  refine Completion.induction_on a
    ((isClosed_eq (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hF)) hF).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hF))) ?_
  intro b
  induction b using Quotient.inductionOn' with
  | _ f =>
    let g := walkSeq μ w hW hPos f
    have hB : F (completeClass μ hW.mass_nonneg hSum ω f) =
        seqTrace μ ω (star g * f) := by
      dsimp only [F]
      rw [completedWalk_class]
      change ⟪(Completion.coe' (denseClass μ hW.mass_nonneg hSum ω g)),
        (Completion.coe' (denseClass μ hW.mass_nonneg hSum ω f))⟫_ℂ = _
      rw [Completion.inner_coe]
      rfl
    change ((F (completeClass μ hW.mass_nonneg hSum ω f)).re : ℂ) =
        F (completeClass μ hW.mass_nonneg hSum ω f) ∧
      0 ≤ (F (completeClass μ hW.mass_nonneg hSum ω f)).re
    rw [hB]
    have hlim := tendsto_seqTrace μ hW.mass_nonneg hSum ω (star g * f)
    have hlimRe := Complex.continuous_re.continuousAt.tendsto.comp hlim
    have hReal (i : ℕ) : ((weightedTrace (μ i) ((star g * f).val i)).re : ℂ) =
        weightedTrace (μ i) ((star g * f).val i) := by
      have ht : star (weightedTrace (μ i) ((star g * f).val i)) =
          weightedTrace (μ i) ((star g * f).val i) := by
        rw [← weightedTrace_star]
        change weightedTrace (μ i) (star (star (rowAverage (μ i) (w i) (f.val i)) * f.val i)) =
          weightedTrace (μ i) (star (rowAverage (μ i) (w i) (f.val i)) * f.val i)
        rw [star_mul, star_star, reversible_inner_trace _ _ _ _ (hPos i) (hW.symmetric i)]
      apply Complex.ext
      · simp
      · have hi := congrArg Complex.im ht
        rw [Complex.star_def, Complex.conj_im] at hi
        simp only [Complex.ofReal_im]
        linarith
    constructor
    · refine tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp hlimRe)
        (hlim.congr' ?_)
      exact Eventually.of_forall fun i => (hReal i).symm
    · refine ge_of_tendsto hlimRe (Eventually.of_forall fun i => ?_)
      exact weightedTrace_walk_nonneg _ _ _ (hPos i) (hW.edge_nonneg i)
        (hW.symmetric i) (hW.row_sum i) (hLazy i)

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
