module

public import Papers.LowTotalDegree.BCSHalting.TracialPositiveSpectralLimit
public import Papers.LowTotalDegree.BCSHalting.SignMajorityAngle
import Mathlib.Tactic

/-! A genuine internal spectral margin event and its tracial Chebyshev
bound. Equality at the threshold is included by the one-sided cutoff. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterMarginEvent

open Filter Topology Matrix CenterSignRounding CenterCoefficientBall CenterSoftSign
open TracialMatrixQuotient TracialHilbertAction TracialDenseBounds TracialSignIndicators
open TracialCenterSpectralCovariance TracialCenterSoftEnergy TracialCenterSignRounding
open TracialPositiveSpectralLimit SignMajorityAngle
open scoped BigOperators Matrix.Norms.Frobenius

def marginCoeff (k c x : ℝ) : ℝ := (1 + soft k (|x| - c)) / 2

theorem margin_cost_scalar {k c : ℝ} (hk : 0 < k) (x : ℝ) :
    (max 0 (c - 2 / k)) ^ 2 * marginCoeff k c x ^ 2 ≤ x ^ 2 := by
  by_cases hm : marginCoeff k c x = 0
  · simp [hm, sq_nonneg]
  have hSupp : c - 2 / k ≤ |x| := by
    by_contra h
    have hP : k * (|x| - c) ≤ -2 := by
      have h' : |x| - c < -(2 / k) := by linarith only [lt_of_not_ge h]
      have hp := mul_lt_mul_of_pos_left h' hk
      have hnorm : k * (-(2 / k)) = -2 := by field_simp
      linarith only [hp, hnorm]
    exact hm (by rw [marginCoeff, soft_neg_one_of_mul_le hP]; norm_num)
  have hCut : max 0 (c - 2 / k) ≤ |x| := max_le (abs_nonneg x) hSupp
  have hSq := (sq_le_sq₀ (le_max_left _ _) (abs_nonneg x)).2 hCut
  rw [sq_abs] at hSq
  have hc : |marginCoeff k c x| ≤ 1 := by
    apply abs_le.mpr
    obtain ⟨hL, hR⟩ := abs_le.mp (soft_abs k (|x| - c))
    unfold marginCoeff
    constructor <;> linarith
  have hmSq := (sq_le_sq₀ (abs_nonneg (marginCoeff k c x))
    (by norm_num : (0 : ℝ) ≤ 1)).2 hc
  rw [sq_abs, one_pow] at hmSq
  exact (mul_le_mul_of_nonneg_left hmSq (sq_nonneg _)).trans (by simpa only [mul_one] using hSq)

theorem finite_margin_cost {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
    (A : Atoms J n) (f : J → ℝ) (c : ℝ) {k : ℝ} (hk : 0 < k) :
    (max 0 (c - 2 / k)) ^ 2 * ‖form A (fun j => marginCoeff k c (f j))‖ ^ 2 ≤
      ‖form A f‖ ^ 2 := by
  rw [norm_sq_form, norm_sq_form, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (margin_cost_scalar (c := c) hk (f j))
    (weight_nonneg A j)
  nlinarith only [h]

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

def marginEvent (hΩ : (Ω : Filter ℕ) ≤ atTop) (f : ∀ i, J i → ℝ) (c : ℝ) : E dim Ω :=
  positiveCut dim Ω Z hΩ (fun i j => |f i j| - c)

theorem margin_isEvent (hΩ : (Ω : Filter ℕ) ≤ atTop) (f : ∀ i, J i → ℝ) (c : ℝ) :
    IsEvent dim Ω (marginEvent dim Ω Z hΩ f c) := positiveCut_isEvent dim Ω Z hΩ _

set_option maxHeartbeats 900000 in
-- Pass through actual coordinate center norms and their tracial limits.
theorem margin_cost_tracial (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) {c : ℝ} (hc : 0 ≤ c) :
    c ^ 2 * mass dim Ω (marginEvent dim Ω Z hΩ f c) ≤
      ‖coeL2 dim Ω (q dim Ω (ofCoefficients dim Z f hf))‖ ^ 2 := by
  let g : ∀ i, J i → ℝ := fun i j => |f i j| - c
  let F := ofCoefficients dim Z f hf
  let a (n : ℕ) := max 0 (c - 2 / ((n : ℝ) + 1))
  obtain ⟨B, hB, hT⟩ := exists_cut_lift dim Ω Z hΩ g
  have hEq (n i : ℕ) : (positiveSeq dim Z g n).val i =
      form (Z i) (fun j => marginCoeff ((n : ℝ) + 1) c (f i j)) := by
    change (1 / 2 : ℂ) • (1 + form (Z i) (fun j => soft ((n : ℝ) + 1) (g i j))) = _
    have hHalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hHalf, ← form_one (Z i), ← form_add, ← form_smul]
    congr 1
    funext j
    unfold marginCoeff g
    ring
  have hBound (n : ℕ) : a n ^ 2 * ‖dense dim Ω (positiveSeq dim Z g n)‖ ^ 2 ≤
      ‖dense dim Ω F‖ ^ 2 := by
    apply le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul ((dense_norm_limit dim Ω (positiveSeq dim Z g n)).pow 2))
      ((dense_norm_limit dim Ω F).pow 2)
    apply Eventually.of_forall
    intro i
    change a n ^ 2 * norm₂ dim i ((positiveSeq dim Z g n).val i) ^ 2 ≤
      norm₂ dim i (form (Z i) (f i)) ^ 2
    rw [hEq, norm₂_sq, norm₂_sq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (finite_margin_cost (Z i) (f i) c (by positivity))
      (by positivity)
  have hZero : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hA : Tendsto a atTop (𝓝 c) := by
    have h := (tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := c)).sub hZero)
    simpa only [sub_zero, max_eq_right hc] using h
  have hLim := le_of_tendsto_of_tendsto ((hA.pow 2).mul (hT.norm.pow 2))
    tendsto_const_nhds (Eventually.of_forall hBound)
  change c ^ 2 * ‖coeL2 dim Ω (q dim Ω B)‖ ^ 2 ≤ _ at hLim
  rw [hB] at hLim
  change c ^ 2 * ‖coeL2 dim Ω (marginEvent dim Ω Z hΩ f c)‖ ^ 2 ≤ _ at hLim
  rw [← mass_eq_norm_sq dim Ω (margin_isEvent dim Ω Z hΩ f c)] at hLim
  exact hLim

end Papers.LowTotalDegree.BCSHalting.TracialCenterMarginEvent
