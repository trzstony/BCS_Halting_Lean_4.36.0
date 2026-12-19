module
public import Papers.LowTotalDegree.BCSHalting.SmoothingSpectral
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic

/-! From the Hilbert quadratic gap to the exact operator-norm estimate
used when taking the diagonal sequence of smoothing powers. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.SmoothingGapPowers
open ContinuousLinearMap
open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Op" => (H →L[ℂ] H)

theorem off_fixed_gap (T P : Op) (hT : 0 ≤ T) (hP : IsStarProjection P)
    (hTP : T * P = P) (hPT : P * T = P) (κ : ℝ) (hκ : κ ≤ 1)
    (hgap : ∀ x, κ * ‖x - P x‖ ^ 2 ≤ (1 - T).reApplyInnerSelf x) :
    0 ≤ T - P ∧ T - P ≤ algebraMap ℝ Op (1 - κ) := by
  have hPP : P * P = P := hP.isIdempotentElem
  have hstar := hP.isSelfAdjoint
  have hs : IsSelfAdjoint (1 - P) := (IsSelfAdjoint.one _).sub hstar
  have hfactor : (1 - P) * T * (1 - P) = T - P := by
    rw [sub_mul, one_mul, hPT, mul_sub, mul_one, sub_mul, hTP, hPP, sub_self, sub_zero]
  have hB : 0 ≤ T - P := hfactor ▸ hs.conjugate_nonneg hT
  refine ⟨hB, ?_⟩
  rw [le_def, isPositive_def']
  constructor
  · rw [Algebra.algebraMap_eq_smul_one]
    have hreal : IsSelfAdjoint (1 - κ) := rfl
    exact (hreal.smul (IsSelfAdjoint.one Op)).sub
      (nonneg_iff_isPositive.mp hB).isSelfAdjoint
  · intro x
    have hone : (1 : Op) x = x := rfl
    have hPact : P (P x) = P x := congrArg (fun A : Op => A x) hPP
    have hPinner : ⟪x, P x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
      have hsym := (nonneg_iff_isPositive.mp hP.nonneg).isSymmetric x (P x)
      change ⟪P x, P x⟫_ℂ = ⟪x, P (P x)⟫_ℂ at hsym
      rw [hPact] at hsym
      exact hsym.symm
    have hPinner' : RCLike.re ⟪P x, x⟫_ℂ = ‖P x‖ ^ 2 := by
      have hsym := (nonneg_iff_isPositive.mp hP.nonneg).isSymmetric x x
      change ⟪P x, x⟫_ℂ = ⟪x, P x⟫_ℂ at hsym
      rw [hsym, hPinner, inner_self_eq_norm_sq]
    have hpyt := norm_sub_sq (𝕜 := ℂ) x (P x)
    rw [hPinner, inner_self_eq_norm_sq] at hpyt
    have hh := hgap x
    simp only [reApplyInnerSelf_apply, sub_apply, hone, inner_sub_left, map_sub,
      inner_self_eq_norm_sq] at hh
    rw [reApplyInnerSelf_apply, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
      hone, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [sub_apply, inner_sub_left, map_sub, hPinner']
    have hmap := (algebraMap ℝ ℂ).map_sub 1 κ
    rw [← hmap, RCLike.algebraMap_eq_ofReal, inner_smul_real_left, RCLike.smul_re,
      inner_self_eq_norm_sq]
    have hpos : 0 ≤ (1 - κ) * ‖P x‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hκ) (sq_nonneg _)
    rw [show ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 - ‖P x‖ ^ 2 by linarith] at hh
    nlinarith only [hh, hpos]

set_option maxHeartbeats 850000 in
-- Resolve the induced ordered C-star algebra of Hilbert endomorphisms.
theorem smoothing_power_difference [NormOneClass Op] (T P : Op) (hT : 0 ≤ T)
    (hP : IsStarProjection P) (hTP : T * P = P) (hPT : P * T = P)
    (κ : ℝ) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hgap : ∀ x, κ * ‖x - P x‖ ^ 2 ≤ (1 - T).reApplyInnerSelf x)
    (j k : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
    ‖T ^ j - T ^ k‖ ≤ (1 - κ) ^ j := by
  have hPP : P * P = P := hP.isIdempotentElem
  obtain ⟨hB, hBnorm⟩ := off_fixed_gap T P hT hP hTP hPT κ hκ₁ hgap
  apply SmoothingSpectral.power_difference T P (T - P) (1 - κ) (by linarith)
    (by linarith) (by abel) hPP _ _ hB hBnorm j k hj hjk
  · rw [sub_mul, hTP, hPP, sub_self]
  · rw [mul_sub, hPT, hPP, sub_self]

end Papers.LowTotalDegree.BCSHalting.SmoothingGapPowers
