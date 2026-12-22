module
public import Papers.LowTotalDegree.BCSHalting.CenterUniformCompression
public import Papers.LowTotalDegree.BCSHalting.TracialMatrixQuotient
import Mathlib.Tactic

/-! When the actual conjugations preserve bounded real center representatives
in the tracial quotient, the uniform finite compression defect vanishes.
All limits range over arbitrary coordinate-box selections. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterCompressionInvariance
open Filter Finset Matrix CenterSignRounding CenterCoefficientBall CenterWalkSmoothing
open CenterWalkCompression CenterUniformCompression ALTMatrixSmoothing TracialMatrixQuotient
open scoped Topology Matrix.Norms.Frobenius BigOperators

variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Fintype S] [Nonempty S]
local notation "M" => Matrix n n ℂ

def centerMap (A : Atoms J n) : M →ₗ[ℝ] M where
  toFun := center A
  map_add' X Y := by
    unfold center
    rw [← form_add]
    congr 1
    funext j
    exact (coeffMap A j).map_add X Y
  map_smul' a X := by
    change form A (coeff A (a • X)) = (a : ℂ) • form A (coeff A X)
    rw [← form_smul]
    congr 1
    funext j
    exact (coeffMap A j).map_smul a X

omit [Nonempty S] in
theorem center_transition_residual (A : Atoms J n) (U : S → unitary M) (f : J → ℝ) :
    let X := form A f
    center A (transition U X) - transition U X =
      (4 * (Fintype.card S : ℝ))⁻¹ • ∑ g,
        ((center A (conjMap (U g) X) - conjMap (U g) X) +
         (center A (conjMap (star (U g)) X) - conjMap (star (U g)) X)) := by
  dsimp only
  change centerMap A (transition U (form A f)) - transition U (form A f) = _
  rw [transition_apply, map_add, map_smul, map_smul, map_sum]
  simp only [map_add, show centerMap A (form A f) = form A f from center_apply_form A f]
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro g _
  change (center A _ + center A _) - (_ + _) = _
  abel

variable {J₀ : ℕ → Type} [∀ i, Fintype (J₀ i)] [∀ i, DecidableEq (J₀ i)]
  {dim : ℕ → ℕ} [∀ i, Nonempty (Fin (dim i))]
local notation "D" i => Matrix (Fin (dim i)) (Fin (dim i)) ℂ

theorem defect_of_invariance (l : Filter ℕ)
    (A : ∀ i, Atoms (J₀ i) (Fin (dim i))) (U : ∀ i, S → unitary (D i))
    (f : ∀ i, J₀ i → ℝ)
    (hinv : ∀ g : S, ∀ b : Bool, ∃ a : ∀ i, J₀ i → ℝ,
      Tendsto (fun i => norm₂ dim i
        (conjMap (if b then star (U i g) else U i g) (form (A i) (f i)) - form (A i) (a i)))
        l (𝓝 0)) :
    Tendsto (fun i => defect (A i) (U i) (f i)) l (𝓝 0) := by
  let X (i : ℕ) := form (A i) (f i)
  let conf (i : ℕ) (g : S) (b : Bool) := conjMap (if b then star (U i g) else U i g) (X i)
  let E (i : ℕ) (g : S) (b : Bool) := center (A i) (conf i g b) - conf i g b
  have hE (g : S) (b : Bool) : Tendsto (fun i => norm₂ dim i (E i g b)) l (𝓝 0) := by
    obtain ⟨a, ha⟩ := hinv g b
    apply tendsto_const_nhds.squeeze ha (fun i => norm₂_nonneg dim i _)
    intro i
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h := center_nearest (A i) (conf i g b) (a i)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [E, norm_sub_rev] using h
  have hs : Tendsto (fun i => ∑ g, (norm₂ dim i (E i g false) + norm₂ dim i (E i g true)))
      l (𝓝 0) := by
    have h := tendsto_finsetSum univ (fun g _ => (hE g false).add (hE g true))
    simpa only [add_zero, sum_const_zero] using h
  let c : ℝ := (4 * (Fintype.card S : ℝ))⁻¹
  have hlim := hs.const_mul c
  simp only [mul_zero] at hlim
  apply tendsto_const_nhds.squeeze hlim (fun i => by unfold defect; positivity)
  intro i
  change ‖center (A i) (transition (U i) (X i)) - transition (U i) (X i)‖ /
    Real.sqrt (Fintype.card (Fin (dim i))) ≤ _
  rw [center_transition_residual]
  change ‖c • ∑ g, (E i g false + E i g true)‖ / Real.sqrt (Fintype.card (Fin (dim i))) ≤ _
  have hc : 0 ≤ c := by dsimp [c]; positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have hb := norm_sum_le (s := (univ : Finset S)) (fun g => E i g false + E i g true)
  have hh := div_le_div_of_nonneg_right hb (Real.sqrt_nonneg (Fintype.card (Fin (dim i))))
  rw [sum_div] at hh
  refine hh.trans ?_
  exact sum_le_sum fun g _ => by
    simp only [norm₂, Fintype.card_fin, ← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

end Papers.LowTotalDegree.BCSHalting.CenterCompressionInvariance
