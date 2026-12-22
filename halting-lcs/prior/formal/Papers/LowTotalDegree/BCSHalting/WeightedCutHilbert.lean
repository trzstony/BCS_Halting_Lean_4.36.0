module
public import Papers.LowTotalDegree.BCSHalting.WeightedCutReplacement
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! The exact Hilbert realizations of weighted distance and Dirichlet energy. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedCutHilbert
open scoped BigOperators
open WeightedCutBoundary WeightedCutGlobal WeightedCoareaEnergy
variable {X : Type} [Fintype X]

noncomputable def measureVector (μ : X → ℝ) : (X → ℝ) →ₗ[ℝ] EuclideanSpace ℝ X :=
  (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm.toLinearMap.comp <|
    LinearMap.pi fun x => Real.sqrt (μ x) • LinearMap.proj x

noncomputable def energyVector (w : X → X → ℝ) :
    (X → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (X × X) :=
  (WithLp.linearEquiv 2 ℝ ((X × X) → ℝ)).symm.toLinearMap.comp <|
    LinearMap.pi fun p => Real.sqrt (w p.1 p.2 / 2) •
      (show (X → ℝ) →ₗ[ℝ] ℝ from LinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) p.1 -
        LinearMap.proj p.2)

theorem measureVector_norm_sq (μ f : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) :
    ‖measureVector μ f‖ ^ 2 = ∑ x, μ x * (f x) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro x _
  change ‖Real.sqrt (μ x) * f x‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hμ x)]

theorem energyVector_norm_sq (w : X → X → ℝ) (f : X → ℝ) (hn : ∀ x y, 0 ≤ w x y) :
    ‖energyVector w f‖ ^ 2 = energy w f := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  unfold energy
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change ‖Real.sqrt (w x y / 2) * (f x - f y)‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (div_nonneg (hn x y) (by norm_num))]
  ring

noncomputable def indicator (s : X → Bool) (x : X) : ℝ := if s x then 1 else 0

theorem energy_indicator (w : X → X → ℝ) (hs : ∀ x y, w x y = w y x) (s : X → Bool) :
    energy w (indicator s) = boundary w s := by
  have he : (∑ x, ∑ y, w x y * (indicator s x - indicator s y) ^ 2) =
      symmetricCut w s := by
    unfold symmetricCut
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    unfold indicator
    cases s x <;> cases s y <;> norm_num
  rw [energy, he, symmetricCut_eq w hs]
  ring

end Papers.LowTotalDegree.BCSHalting.WeightedCutHilbert
