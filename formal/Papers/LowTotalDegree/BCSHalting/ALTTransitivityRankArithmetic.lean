module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Along a two-step high path each of the three block ranks is at least
(1−6ρ) times their common maximum. This is independent of coordinate
class size and uses only the two local dimension comparisons. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTTransitivityRankArithmetic

theorem near_ranks_three (a b c ρ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 8)
    (hAB : (1 - 3 * ρ) * max a b ≤ min a b)
    (hBC : (1 - 3 * ρ) * max b c ≤ min b c) :
    (1 - 6 * ρ) * max (max a b) c ≤ min a b ∧
      (1 - 6 * ρ) * max (max a b) c ≤ min b c := by
  let k := 1 - 3 * ρ
  let L := max (max a b) c
  have hk : 0 ≤ k := by dsimp [k]; linarith
  have hk' : k ≤ 1 := by dsimp [k]; linarith
  have hk₂ : k * k ≤ k := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hk' hk)
  have hkL : 0 ≤ L := ha.trans (le_max_left _ _ |>.trans (le_max_left _ _))
  have hab : k * a ≤ b := (mul_le_mul_of_nonneg_left (le_max_left _ _) hk).trans
    (hAB.trans (min_le_right _ _))
  have hba : k * b ≤ a := (mul_le_mul_of_nonneg_left (le_max_right _ _) hk).trans
    (hAB.trans (min_le_left _ _))
  have hbc : k * b ≤ c := (mul_le_mul_of_nonneg_left (le_max_left _ _) hk).trans
    (hBC.trans (min_le_right _ _))
  have hcb : k * c ≤ b := (mul_le_mul_of_nonneg_left (le_max_right _ _) hk).trans
    (hBC.trans (min_le_left _ _))
  have hl (x : ℝ) (hx : 0 ≤ x) : k * x ≤ x := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hk' hx)
  have hLA : (k * k) * L ≤ a := by
    unfold L
    rw [mul_max_of_nonneg _ _ (mul_nonneg hk hk), mul_max_of_nonneg _ _ (mul_nonneg hk hk)]
    apply max_le
    · exact max_le ((mul_le_mul_of_nonneg_right hk₂ ha).trans (hl a ha))
        ((mul_le_mul_of_nonneg_right hk₂ hb).trans hba)
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hcb hk).trans hba
  have hLB : (k * k) * L ≤ b := by
    unfold L
    rw [mul_max_of_nonneg _ _ (mul_nonneg hk hk), mul_max_of_nonneg _ _ (mul_nonneg hk hk)]
    exact max_le (max_le ((mul_le_mul_of_nonneg_right hk₂ ha).trans hab)
      ((mul_le_mul_of_nonneg_right hk₂ hb).trans (hl b hb)))
      ((mul_le_mul_of_nonneg_right hk₂ hc).trans hcb)
  have hLC : (k * k) * L ≤ c := by
    unfold L
    rw [mul_max_of_nonneg _ _ (mul_nonneg hk hk), mul_max_of_nonneg _ _ (mul_nonneg hk hk)]
    apply max_le
    · apply max_le
      · rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hab hk).trans hbc
      · exact (mul_le_mul_of_nonneg_right hk₂ hb).trans hbc
    · exact (mul_le_mul_of_nonneg_right hk₂ hc).trans (hl c hc)
  have hL : (1 - 6 * ρ) * L ≤ (k * k) * L := by
    apply mul_le_mul_of_nonneg_right _ hkL
    dsimp [k]
    nlinarith only [sq_nonneg ρ]
  exact ⟨hL.trans (le_min hLA hLB), hL.trans (le_min hLB hLC)⟩

end Papers.LowTotalDegree.BCSHalting.ALTTransitivityRankArithmetic
