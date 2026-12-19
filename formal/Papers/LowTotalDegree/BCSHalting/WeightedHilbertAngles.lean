module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Weighted Hilbert-space averaging behind the fixed-span angle
bound. The exceptional pairs are exactly the intersecting tuples
when instantiated with the manuscript's coordinate permutations. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedHilbertAngles

open Finset
open scoped BigOperators InnerProductSpace

variable {I J H : Type*} [Fintype I] [Fintype J]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def average (w : I → ℝ) (v : I → H) : H := ∑ i, w i • v i

def badMass (w : I → ℝ) (z : J → ℝ) (bad : I → J → Prop) : ℝ := by
  classical
  exact ∑ i, ∑ j, w i * z j * (if bad i j then 1 else 0)

theorem inner_average (w : I → ℝ) (z : J → ℝ) (v : I → H) (u : J → H) :
    ⟪average w v, average z u⟫_ℝ = ∑ i, ∑ j, w i * z j * ⟪v i, u j⟫_ℝ := by
  unfold average
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- A generator moves the average by at most twice the mass of vectors
it can move. The vectors outside the exceptional set are fixed. -/
theorem average_move (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (v : I → H)
    (hNorm : ∀ i, ‖v i‖ ≤ 1) (U : H →ₗᵢ[ℝ] H)
    (bad : I → Prop) [DecidablePred bad] (hFix : ∀ i, ¬ bad i → U (v i) = v i) :
    ‖U (average w v) - average w v‖ ≤ 2 * ∑ i, w i * (if bad i then 1 else 0) := by
  simp only [average, map_sum, map_smul, ← sum_sub_distrib, ← smul_sub]
  calc
    _ ≤ ∑ i, ‖w i • (U (v i) - v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, 2 * (w i * (if bad i then 1 else 0)) := by
      apply sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_of_nonneg (hw i)]
      by_cases hi : bad i
      · rw [ite_eq_left hi, mul_one, mul_comm 2 (w i)]
        apply mul_le_mul_of_nonneg_left _ (hw i)
        exact (norm_sub_le _ _).trans (by rw [LinearIsometry.norm_map]; linarith [hNorm i])
      · simp [hi, hFix i hi]
    _ = _ := (mul_sum _ _ _).symm

theorem badMass_le_one (w : I → ℝ) (z : J → ℝ) (bad : I → J → Prop)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ j, 0 ≤ z j) (hws : ∑ i, w i = 1) (hzs : ∑ j, z j = 1) :
    badMass w z bad ≤ 1 := by
  classical
  unfold badMass
  calc
    _ ≤ ∑ i, ∑ j, w i * z j := by
      apply sum_le_sum
      intro i _
      exact sum_le_sum fun j _ => by
        split <;> simp [mul_nonneg (hw i) (hz j)]
    _ = 1 := by simp only [← mul_sum, hzs, mul_one, hws]

/-- The exceptional-pair probability alone bounds the squared norm
of an average of residuals orthogonal on all good pairs. -/
theorem residual_average_bound (w : I → ℝ) (v : I → H) (bad : I → I → Prop)
    (hw : ∀ i, 0 ≤ w i) (hNorm : ∀ i, ‖v i‖ ≤ 1)
    (hOrth : ∀ i j, ¬ bad i j → ⟪v i, v j⟫_ℝ = 0) :
    ‖average w v‖ ^ 2 ≤ badMass w w bad := by
  classical
  rw [← real_inner_self_eq_norm_sq, inner_average]
  unfold badMass
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
  by_cases h : bad i j
  · rw [ite_eq_left h]
    calc
      _ ≤ |⟪v i, v j⟫_ℝ| := le_abs_self _
      _ ≤ ‖v i‖ * ‖v j‖ := by
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (v i) (v j)
      _ ≤ 1 := by nlinarith [norm_nonneg (v i), norm_nonneg (v j),
        mul_le_mul (hNorm i) (hNorm j) (norm_nonneg (v j)) (zero_le_one' ℝ)]
  · rw [ite_eq_right h, hOrth i j h]

/-- If all good cross pairs have one common inner product, that
inner product is controlled by the average norms and the bad mass.
The coefficient of the bad mass is exactly one. -/
theorem good_cross_bound (w : I → ℝ) (z : J → ℝ) (v : I → H) (u : J → H)
    (bad : I → J → Prop) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ j, 0 ≤ z j)
    (hws : ∑ i, w i = 1) (hzs : ∑ j, z j = 1)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hGood : ∀ i j, ¬ bad i j → ⟪v i, u j⟫_ℝ = r) :
    (1 - badMass w z bad) * |r| ≤ ‖average w v‖ * ‖average z u‖ + badMass w z bad := by
  classical
  let err i j := if bad i j then ⟪v i, u j⟫_ℝ else 0
  let rem := ∑ i, ∑ j, w i * z j * err i j
  let p := badMass w z bad
  have hp : p ≤ 1 := badMass_le_one w z bad hw hz hws hzs
  have hNorm (i : I) (j : J) : ‖v i‖ * ‖u j‖ ≤ 1 := by
    simpa only [mul_one] using mul_le_mul (hv i) (hu j) (norm_nonneg (u j)) (zero_le_one' ℝ)
  have hR : |rem| ≤ p := by
    unfold rem p badMass
    calc
      _ ≤ ∑ i, |∑ j, w i * z j * err i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, w i * z j * (if bad i j then 1 else 0) := by
        apply sum_le_sum
        intro i _
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hw i) (hz j))]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hz j))
        by_cases hh : bad i j
        · simp only [err, ite_eq_left hh]
          have hBound : |⟪v i, u j⟫_ℝ| ≤ ‖v i‖ * ‖u j‖ := by
            simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (v i) (u j)
          exact hBound.trans (hNorm i j)
        · simp [err, hh]
  have hPair (i : I) (j : J) :
      ⟪v i, u j⟫_ℝ = r * (1 - (if bad i j then 1 else 0)) + err i j := by
    by_cases hh : bad i j
    · simp [err, hh]
    · simp [err, hh, hGood i j hh]
  have hSplit : ⟪average w v, average z u⟫_ℝ = r * (1 - p) + rem := by
    rw [inner_average]
    calc
      _ = ∑ i, ∑ j,
            ((r * (w i * z j) - r * (w i * z j * (if bad i j then 1 else 0))) +
              w i * z j * err i j) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        rw [hPair]
        ring
      _ = _ := by
        simp only [rem, p, badMass, sum_add_distrib, sum_sub_distrib, ← mul_sum, hzs, mul_one, hws]
        ring
  have hEq : (1 - p) * r = ⟪average w v, average z u⟫_ℝ - rem := by linarith
  change (1 - p) * |r| ≤ ‖average w v‖ * ‖average z u‖ + p
  rw [← abs_of_nonneg (sub_nonneg.mpr hp), ← abs_mul, hEq]
  refine (abs_sub _ _).trans (add_le_add ?_ hR)
  simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (average w v) (average z u)

/-- The numerical rearrangement of the averaging estimate, with the
intersection probability (k\ell / m) and mean-norm factor (C). -/
theorem angle_of_average_bound (m k ell C p corr : ℝ)
    (hm : 0 < m) (hsize : k * ell < m) (hCorr : 0 ≤ corr)
    (hp : p ≤ k * ell / m)
    (hAvg : (1 - p) * corr ≤ C * (k * ell / m) + p) :
    corr ≤ (C + 1) * (k * ell) / (m - k * ell) := by
  apply (le_div_iff₀ (sub_pos.mpr hsize)).mpr
  have h : (1 - k * ell / m) * corr ≤ (C + 1) * (k * ell / m) := by
    calc
      _ ≤ (1 - p) * corr := mul_le_mul_of_nonneg_right (sub_le_sub_left hp _) hCorr
      _ ≤ C * (k * ell / m) + p := hAvg
      _ ≤ C * (k * ell / m) + k * ell / m := add_le_add_right hp _
      _ = _ := by ring
  have hd := mul_le_mul_of_nonneg_right h hm.le
  convert hd using 1 <;> field_simp

end Papers.LowTotalDegree.BCSHalting.WeightedHilbertAngles
