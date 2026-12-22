module

public import Papers.LowTotalDegree.BCSHalting.ALTActualPowerProductEnergy
public import Papers.LowTotalDegree.BCSHalting.ALTSmoothingBounds
import Mathlib.Tactic

/-! The smoothed energy square root is a seminorm and high eigenvectors
remain low-energy after Frobenius-close polar completion. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualHighEnergy

open Matrix ALTMatrixSmoothing ALTSmoothingBounds ALTPowerConjugationAverage
open ALTActualPowerProductEnergy ALTEnergyVectors ALTMatrixCoarea ALTBadRectangleDefect
open ALTProjectionThreshold ALTResolventDissipation
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d S k : Type} [Fintype d] [DecidableEq d] [Fintype S] [Nonempty S]
  [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ

theorem average_dissipation_nonneg (U : S → unitary M) (X : M) :
    0 ≤ dissipation (conjugationAverage U) X := by
  have h : 0 ≤ energy U X := by unfold energy; positivity
  rw [average_dissipation_eq] at h
  exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * (Fintype.card S : ℝ))).mp h

theorem average_energy_triangle (U : S → unitary M) (X Y : M) :
    √(dissipation (conjugationAverage U) (X + Y)) ≤
      √(dissipation (conjugationAverage U) X) + √(dissipation (conjugationAverage U) Y) := by
  let c : ℝ := 2 * Fintype.card S
  have hc : 0 < c := by dsimp [c]; positivity
  have h := norm_add_le (rawEnergyVec U X) (rawEnergyVec U Y)
  rw [← map_add] at h
  have he (Z : M) : ‖rawEnergyVec U Z‖ =
      √c * √(dissipation (conjugationAverage U) Z) := by
    rw [← Real.sqrt_sq (norm_nonneg (rawEnergyVec U Z)), rawEnergy_norm_sq,
      average_dissipation_eq, Real.sqrt_mul hc.le]
  simp_rw [he, ← mul_add] at h
  exact le_of_mul_le_mul_left h (Real.sqrt_pos.mpr hc)

theorem power_energy_triangle (U : k → unitary M) (N : ℕ) (X Y : M) :
    √(dissipation (transition U ^ N) (X + Y)) ≤
      √(dissipation (transition U ^ N) X) + √(dissipation (transition U ^ N) Y) := by
  let m := transition_power_model U N
  let _ : Fintype m.index := m.finite
  let _ : Nonempty m.index := m.inhabited
  have h := average_energy_triangle m.unit X Y
  rw [← m.eq_map] at h
  exact h

theorem power_energy_le_two (U : k → unitary M) (N : ℕ) (X : M) :
    dissipation (transition U ^ N) X ≤ 2 * ‖X‖ ^ 2 := by
  have h : |rInner X ((transition U ^ N) X)| ≤ ‖X‖ * ‖(transition U ^ N) X‖ :=
    trace_cauchy _ _
  have he : ‖X‖ * ‖(transition U ^ N) X‖ ≤ ‖X‖ ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (power_norm_le U N X) (norm_nonneg _)
  have hn := ((abs_le.mp (h.trans he))).1
  unfold dissipation
  linarith only [hn]

theorem polar_high_energy (U : k → unitary M) (N : ℕ) (v u : M) (lam ρ : ℝ)
    (hρ : 0 ≤ ρ) (hHi : 1 - ρ ≤ lam)
    (hEig : (transition U ^ N) v = lam • v) :
    √(dissipation (transition U ^ N) u) ≤ √ρ * ‖v‖ + √2 * ‖u - v‖ := by
  have hV : dissipation (transition U ^ N) v ≤ ρ * ‖v‖ ^ 2 := by
    rw [dissipation, hEig, rInner_smul_right, show rInner v v = ‖v‖ ^ 2 from
      (frobenius_sq_trace v).symm]
    nlinarith only [mul_le_mul_of_nonneg_right hHi (sq_nonneg ‖v‖)]
  have h₁ : √(dissipation (transition U ^ N) v) ≤ √ρ * ‖v‖ := by
    have h := Real.sqrt_le_sqrt hV
    rwa [Real.sqrt_mul hρ, Real.sqrt_sq (norm_nonneg _)] at h
  have h₂ : √(dissipation (transition U ^ N) (u - v)) ≤ √2 * ‖u - v‖ := by
    have h := Real.sqrt_le_sqrt (power_energy_le_two U N (u - v))
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (norm_nonneg _)] at h
  have h := power_energy_triangle U N v (u - v)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add h₁ h₂)

end Papers.LowTotalDegree.BCSHalting.ALTActualHighEnergy
