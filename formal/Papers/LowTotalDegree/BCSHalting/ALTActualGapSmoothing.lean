module

public import Papers.LowTotalDegree.BCSHalting.ALTLazyOperatorBridge
public import Papers.LowTotalDegree.BCSHalting.ALTProjectedSmoothing
public import Papers.LowTotalDegree.BCSHalting.SmoothingGapPowers
import Mathlib.Tactic

/-! Actual ALT smoothing under a spectral gap for the common fixed
space of the completed conjugation action of the finite tuple. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualGapSmoothing

open Filter ALTTracialTransition ALTTracialEnergy TracialHilbertAction
open ALTLazyOperatorBridge ALTProjectedSmoothing ALTBadCornerBudgets ALTMatrixSmoothing
open HilbertFixedProjection SmoothingGapPowers
open scoped Topology

variable {k : Type}
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

def isoFamily (U : k → Units dim) (g : k ⊕ k) : L2 dim Ω →ₗᵢ[ℂ] L2 dim Ω :=
  (Unitary.linearIsometryEquiv (unitRep dim Ω (g.elim U (fun j => (U j)⁻¹)))).toLinearIsometry

def familyProjection (U : k → Units dim) : Op dim Ω :=
  expectation (isoFamily dim Ω U)

theorem projection_star (U : k → Units dim) : IsStarProjection (familyProjection dim Ω U) :=
  isStarProjection_starProjection

theorem projection_fixed (U : k → Units dim) (x : L2 dim Ω) (g : k) :
    completedConj dim Ω (U g) (familyProjection dim Ω U x) = familyProjection dim Ω U x :=
  expectation_fixed (isoFamily dim Ω U) x (.inl g)

theorem projection_fixed_inv (U : k → Units dim) (x : L2 dim Ω) (g : k) :
    completedConj dim Ω (U g)⁻¹ (familyProjection dim Ω U x) = familyProjection dim Ω U x :=
  expectation_fixed (isoFamily dim Ω U) x (.inr g)

theorem absorbs_conj (U : k → Units dim) (x : L2 dim Ω) (g : k) :
    familyProjection dim Ω U (completedConj dim Ω (U g) x) = familyProjection dim Ω U x :=
  expectation_absorbs (isoFamily dim Ω U) (.inl g) x

theorem absorbs_conj_inv (U : k → Units dim) (x : L2 dim Ω) (g : k) :
    familyProjection dim Ω U (completedConj dim Ω (U g)⁻¹ x) = familyProjection dim Ω U x :=
  expectation_absorbs (isoFamily dim Ω U) (.inr g) x

variable [Fintype k] [Nonempty k]

theorem lazy_constant (x : L2 dim Ω) :
    (1 / 2 : ℂ) • x + (4 * (↑(Fintype.card k : ℝ) : ℂ))⁻¹ • (∑ _ : k, (x + x)) = x := by
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    ← two_smul ℂ, smul_smul, ← add_smul]
  have hk : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (↑(Fintype.card k : ℝ) : ℂ) = (Fintype.card k : ℂ) := by simp
  rw [hc]
  have he : (1 / 2 : ℂ) + (4 * (Fintype.card k : ℂ))⁻¹ * ((Fintype.card k : ℂ) * 2) = 1 := by
    field_simp; ring
  rw [he, one_smul]

theorem transition_proj (U : k → Units dim) :
    completedTransition dim Ω U * familyProjection dim Ω U = familyProjection dim Ω U := by
  ext x
  rw [mul_apply_eq_comp]
  simp only [completedTransition, add_apply, smul_apply, ContinuousLinearMap.id_apply, sum_apply,
    projection_fixed, projection_fixed_inv]
  exact lazy_constant (k := k) dim Ω (familyProjection dim Ω U x)

theorem proj_transition (U : k → Units dim) :
    familyProjection dim Ω U * completedTransition dim Ω U = familyProjection dim Ω U := by
  ext x
  rw [mul_apply_eq_comp]
  simp only [completedTransition, add_apply, smul_apply, ContinuousLinearMap.id_apply, sum_apply,
    map_add, map_smul, map_sum, absorbs_conj, absorbs_conj_inv]
  exact lazy_constant (k := k) dim Ω (familyProjection dim Ω U x)

omit [Nonempty k] in
theorem energy_projection_zero (U : k → Units dim) (x : L2 dim Ω) :
    completedEnergy dim Ω U (familyProjection dim Ω U x) = 0 := by
  simp only [completedEnergy, projection_fixed, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, zero_div]

omit [Nonempty k] in
theorem energy_residual (U : k → Units dim) (x : L2 dim Ω) :
    completedEnergy dim Ω U (x - familyProjection dim Ω U x) = completedEnergy dim Ω U x := by
  unfold completedEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [map_sub, projection_fixed, sub_sub_sub_cancel_right]

omit [Nonempty k] in
theorem whole_gap_of_complement (U : k → Units dim) (κ : ℝ)
    (h : ∀ x ∈ (fixedSubspace (isoFamily dim Ω U))ᗮ, κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x)
    (x : L2 dim Ω) :
    κ * ‖x - familyProjection dim Ω U x‖ ^ 2 ≤ completedEnergy dim Ω U x := by
  rw [← energy_residual dim Ω U x]
  exact h _ (expectation_residual_orthogonal (isoFamily dim Ω U) x)

set_option maxHeartbeats 800000 in
-- Instantiate the power bounds on the actual completed continuous operators.
theorem projections_rate [NormOneClass (Op dim Ω)] (U : k → Units dim) (κ : ℝ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hg : ∀ x, κ * ‖x - familyProjection dim Ω U x‖ ^ 2 ≤ completedEnergy dim Ω U x) :
    (∀ j l, 1 ≤ j → j ≤ l → ‖completedTransition dim Ω U ^ j -
      completedTransition dim Ω U ^ l‖ ≤ (1 - κ) ^ j) ∧
    (∀ j, 1 ≤ j → ‖completedTransition dim Ω U ^ j - familyProjection dim Ω U‖ ≤ (1 - κ) ^ j) := by
  let T := completedTransition dim Ω U
  let P := familyProjection dim Ω U
  have hT : 0 ≤ T := by
    change 0 ≤ completedTransition dim Ω U
    rw [completedTransition_eq_lazy]
    exact LazyKazhdanGap.lazy_psd _
  have hP := projection_star dim Ω U
  have hTP := transition_proj dim Ω U
  have hPT := proj_transition dim Ω U
  have hG (x : L2 dim Ω) : κ * ‖x - P x‖ ^ 2 ≤ (1 - T).reApplyInnerSelf x := by
    rw [completedEnergy_eq_form]
    exact hg x
  constructor
  · intro j l hj hjl
    exact smoothing_power_difference T P hT hP hTP hPT κ hκ0 hκ1 hG j l hj hjl
  · intro j hj
    obtain ⟨hB, hBound⟩ := off_fixed_gap T P hT hP hTP hPT κ hκ1 hG
    have hN := (CStarAlgebra.norm_le_iff_le_algebraMap (T - P) (sub_nonneg.mpr hκ1) hB).2 hBound
    have hBP : (T - P) * P = 0 := by rw [sub_mul, hTP, hP.isIdempotentElem, sub_self]
    have hPB : P * (T - P) = 0 := by rw [mul_sub, hPT, hP.isIdempotentElem, sub_self]
    have hs : T ^ j = P + (T - P)^j :=
      SmoothingSpectral.power_split T P (T - P) (by abel) hP.isIdempotentElem hBP hPB j hj
    change ‖T ^ j - P‖ ≤ _
    rw [hs, add_sub_cancel_left]
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hN _)

theorem exists_controls_of_gap [NormOneClass (Op dim Ω)] (U : k → Units dim) (κ : ℝ)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hΩ : (↑Ω : Filter ℕ) ≤ atTop)
    (hg : ∀ x ∈ (fixedSubspace (isoFamily dim Ω U))ᗮ, κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x) :
    ∃ d : ℕ → ℕ, ∃ β : ℕ → ℝ, Tendsto d Ω atTop ∧
      Tendsto β Ω (𝓝 0) ∧ (∀ i, 0 ≤ β i) ∧
      ∀ i, UniformControls (fun g => U g i) (transition (fun g => U g i) ^ d i) κ (β i) := by
  have hgap := whole_gap_of_complement dim Ω U κ hg
  obtain ⟨hPair, hRate⟩ := projections_rate dim Ω U κ hκ0.le hκ1 hgap
  exact exists_coordinate_controls dim Ω U (familyProjection dim Ω U) κ (1 - κ) hκ0
    (sub_nonneg.mpr hκ1) (by linarith) hΩ hPair hRate hgap (energy_projection_zero dim Ω U)

end Papers.LowTotalDegree.BCSHalting.ALTActualGapSmoothing
