module

public import Papers.LowTotalDegree.BCSHalting.WeightedInvariantCompletedWalk
public import Papers.LowTotalDegree.BCSHalting.WeightedCompletedSmoothing
import Mathlib.Tactic

/-! The four realization fields used by weighted smoothing on the
actual weighted tracial completion. No abstract lift is an assumption. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Filter Finset UniformSpace ContinuousLinearMap WeightedUniformSmoothing WeightedCutHilbert
open scoped BigOperators Topology InnerProductSpace

variable {X : ℕ → Type} [∀ i, Fintype (X i)]

def realWalk (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (i : ℕ) :
    (X i → ℝ) →ₗ[ℝ] (X i → ℝ) where
  toFun f x := ∑ y, transition (μ i) (w i) x y * f y
  map_add' f g := funext fun x => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r f := funext fun x => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun y _ => by ring

theorem rowAverage_ofReal (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ)
    (i : ℕ) (f : X i → ℝ) (x : X i) :
    rowAverage (μ i) (w i) (fun y => (f y : ℂ)) x = (realWalk μ w i f x : ℂ) := by
  simp only [rowAverage, weightedTrace, realWalk, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.ofReal_sum, Complex.ofReal_mul]

variable (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
variable (hPos : ∀ i x, 0 < μ i x) (hSum : ∀ i, ∑ x, μ i x = 1) (ω : Ultrafilter ℕ)

include hW hPos in
theorem realWalk_power_bound (i d : ℕ) (f : Test (X := X) i) (x : X i) :
    |(realWalk μ w i ^ d) f.val x| ≤ 1 := by
  induction d generalizing x with
  | zero => exact f.property x
  | succ d ih =>
    let g := (realWalk μ w i ^ d) f.val
    have hC := rowAverage_bound (μ i) (w i) (fun y => (g y : ℂ)) (hPos i) (hW.edge_nonneg i)
      (hW.row_sum i) 1 (fun y => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact ih y) x
    rw [rowAverage_ofReal μ w i g x, Complex.norm_real, Real.norm_eq_abs] at hC
    rw [pow_succ', mul_apply_eq_comp]
    exact hC

theorem finite_iterates_eq (f : ∀ i, Test (X := X) i) (j : ℕ) :
    ∀ i x, ((walkSeq μ w hW hPos)^[j] (complexTests f)).val i x =
      ((realWalk μ w i ^ j) (f i).val x : ℂ) := by
  induction j with
  | zero => intro i x; rfl
  | succ j ih =>
    intro i x
    rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp]
    change rowAverage (μ i) (w i) (((walkSeq μ w hW hPos)^[j] (complexTests f)).val i) x = _
    rw [funext (ih i), rowAverage_ofReal]

include hW in
theorem finite_energy_ofReal (i : ℕ) (f : X i → ℝ) :
    dirichletSq (w i) (fun x => (f x : ℂ)) = ‖energyVector (w i) f‖ ^ 2 := by
  rw [energyVector_norm_sq _ _ (hW.edge_nonneg i)]
  simp only [dirichletSq, WeightedCoareaEnergy.energy, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

theorem completed_energy_limit (f : BoundedSeq X) :
    Tendsto (fun i => dirichletSq (w i) (f.val i)) ω
      (𝓝 ((1 - completedWalk μ w hW hPos hSum ω).reApplyInnerSelf
        (completeClass μ hW.mass_nonneg hSum ω f))) := by
  let g := walkSeq μ w hW hPos f
  have hI : (1 - completedWalk μ w hW hPos hSum ω).reApplyInnerSelf
      (completeClass μ hW.mass_nonneg hSum ω f) =
        (seqTrace μ ω (star f * (f - g))).re := by
    rw [reApplyInnerSelf_apply, sub_apply]
    change RCLike.re ⟪completeClass μ hW.mass_nonneg hSum ω f -
        completedWalk μ w hW hPos hSum ω (completeClass μ hW.mass_nonneg hSum ω f),
        completeClass μ hW.mass_nonneg hSum ω f⟫_ℂ = _
    rw [completedWalk_class, ← completeClass_sub, inner_re_symm]
    change Complex.re ⟪(Completion.coe' (denseClass μ hW.mass_nonneg hSum ω f)),
      (Completion.coe' (denseClass μ hW.mass_nonneg hSum ω (f - g)))⟫_ℂ = _
    rw [Completion.inner_coe]
    rfl
  rw [hI]
  have hL := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_seqTrace μ hW.mass_nonneg hSum ω (star f * (f - g)))
  exact hL.congr' (Eventually.of_forall fun i =>
    (dirichletSq_trace (μ i) (w i) (f.val i) (hPos i) (hW.row_sum i) (hW.symmetric i)).symm)

/-- The exact bounded-test realization used by the generic completed
smoothing theorem, constructed on the weighted tracial completion. -/
def actualRealization :
    WeightedCompletedSmoothing.Realization (ω : Filter ℕ) w μ (realWalk μ w)
      (realWalk_power_bound μ w hW hPos) (completedWalk μ w hW hPos hSum ω) where
  lift := weightedTestLift μ hW.mass_nonneg hSum ω
  bound := weightedTestLift_bound μ hW.mass_nonneg hSum ω
  distance := weightedTestLift_distance μ hW.mass_nonneg hSum ω
  energy f := by
    refine (completed_energy_limit μ w hW hPos hSum ω (complexTests f)).congr' ?_
    exact Eventually.of_forall fun i => finite_energy_ofReal (μ := μ) (w := w) hW i (f i).val
  power j f := by
    change completeClass μ hW.mass_nonneg hSum ω
        (complexTests (WeightedCompletedSmoothing.iterate (realWalk μ w)
          (realWalk_power_bound μ w hW hPos) (fun _ => j) f)) =
      (completedWalk μ w hW hPos hSum ω ^ j)
        (completeClass μ hW.mass_nonneg hSum ω (complexTests f))
    rw [completedWalk_class_pow]
    congr 1
    exact Subtype.ext (funext fun i => funext fun x =>
      (finite_iterates_eq μ w hW hPos f j i x).symm)

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
