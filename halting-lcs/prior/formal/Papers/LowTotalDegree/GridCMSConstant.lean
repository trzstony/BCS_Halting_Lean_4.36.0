module

public import Mathlib.Tactic

/-! The exact constant in the CMS hyperplane bound, separating the
small-cover and large-cover cases. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

theorem cms_hyperplane_constant {m : ℕ} (hm : 3 ≤ m)
    {τ ρ z δ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hρ : 0 ≤ ρ) (hz : 0 ≤ z) (hδ : δ ≤ 1)
    (hcover : ((m : ℝ) - 2) / (4 * ((m : ℝ) - 1)) * τ ^ (m - 1) * z ≤ ρ)
    (hdecode : z < (((m : ℝ) - 1) / (m : ℝ)) * τ → δ ≤ ρ + z) :
    δ ≤ (12 / τ ^ m) * ρ := by
  have hm₃ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by linarith
  have hm₁ : 0 < (m : ℝ) - 1 := by linarith
  have hm₂ : 0 ≤ (m : ℝ) - 2 := by linarith
  let c := ((m : ℝ) - 2) / (4 * ((m : ℝ) - 1))
  let t := τ ^ (m - 1)
  have hc : 0 ≤ c := div_nonneg hm₂ (by positivity)
  have ht : 0 ≤ t := by positivity
  have htm : τ ^ m = t * τ := by dsimp [t]; nth_rw 1 [show m = (m - 1) + 1 by omega]; rw [pow_succ]
  have hτm : 0 < τ ^ m := by positivity
  have hτm₁ : τ ^ m ≤ 1 := pow_le_one₀ hτ.le hτ₁
  have hg : δ * τ ^ m ≤ 12 * ρ := by
    by_cases hs : z < (((m : ℝ) - 1) / (m : ℝ)) * τ
    · have hsmall := hdecode hs
      have hc₈ : 1 / 8 ≤ c := by
        dsimp [c]
        apply (le_div_iff₀ (show 0 < 4 * ((m : ℝ) - 1) by positivity)).2
        linarith
      have hz₈ : t * z ≤ 8 * ρ := by
        have h := mul_le_mul_of_nonneg_right hc₈ (show 0 ≤ t * z by positivity)
        change c * t * z ≤ ρ at hcover
        nlinarith only [hcover, h]
      calc
        δ * τ ^ m ≤ (ρ + z) * τ ^ m := mul_le_mul_of_nonneg_right hsmall hτm.le
        _ = ρ * τ ^ m + z * τ ^ m := by ring
        _ ≤ ρ + t * z := by
          rw [htm]
          exact add_le_add
            (by rw [← htm]; exact mul_le_of_le_one_right hρ hτm₁)
            (by rw [show z * (t * τ) = (t * z) * τ by ring]
                exact mul_le_of_le_one_right (by positivity) hτ₁)
        _ ≤ 12 * ρ := by linarith
    · have hz' := le_of_not_gt hs
      have hc₁₂ : 1 / 12 ≤ ((m : ℝ) - 2) / (4 * (m : ℝ)) := by
        apply (le_div_iff₀ (show 0 < 4 * (m : ℝ) by positivity)).2
        linarith
      have hcoef : c * (((m : ℝ) - 1) / (m : ℝ)) = ((m : ℝ) - 2) / (4 * (m : ℝ)) := by
        dsimp [c]
        field_simp
      have hcap : (1 / 12) * τ ^ m ≤ ρ := calc
        _ ≤ (((m : ℝ) - 2) / (4 * (m : ℝ))) * τ ^ m :=
          mul_le_mul_of_nonneg_right hc₁₂ hτm.le
        _ = (c * t) * ((((m : ℝ) - 1) / (m : ℝ)) * τ) := by rw [htm, ← hcoef]; ring
        _ ≤ c * t * z := mul_le_mul_of_nonneg_left hz' (mul_nonneg hc ht)
        _ ≤ ρ := hcover
      exact (mul_le_of_le_one_left hτm.le hδ).trans (by linarith)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hτm).2 hg

end Papers.LowTotalDegree.Grid
