module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The scalar closing argument of main.tex, after the operator estimates (e5)–(e9).
The operator hypotheses of this lemma are separate obligations, not assumed
proofs of the manuscript's prediction theorem. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

/-- Close the residual optimization inequalities used in the simultaneous prediction proof. -/
theorem ensemble_scalar_close {e s s' h h' κ : ℝ}
    (he : 0 ≤ e) (hs : 0 ≤ s) (hκ : 0 < κ) (hk : κ ≤ 1)
    (hmass : h ≤ κ⁻¹ * (Real.sqrt e + 25 * Real.sqrt s) ^ 2)
    (hcost : s' ≤ 3 * s / 4 + 11 * Real.sqrt (s * e) + 8 * e)
    (hchange : h' - h ≤ s + 119 * Real.sqrt (s * e) + 2 * e)
    (hopt : s ≤ s' + (h' - h) / 8) :
    s + h ≤ 2 ^ (25 : ℕ) * κ⁻¹ * e := by
  have he2 := Real.sq_sqrt he
  have hs2 := Real.sq_sqrt hs
  have hse := Real.sqrt_mul hs e
  have hquadratic : s ≤ 208 * (Real.sqrt s * Real.sqrt e) + 66 * e := by
    rw [hse] at hcost hchange
    have hn : 0 ≤ Real.sqrt s * Real.sqrt e :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hsqrt : Real.sqrt s ≤ 220 * Real.sqrt e := by
    by_contra! hn
    have hpos : 0 < Real.sqrt s - 220 * Real.sqrt e := sub_pos.mpr hn
    have hpos' : 0 < Real.sqrt s + 12 * Real.sqrt e := by
      have hE := Real.sqrt_nonneg e
      linarith
    have hp := mul_pos hpos hpos'
    nlinarith only [hp, he2, hs2, hquadratic, he]
  have hx : (Real.sqrt s) ^ 2 ≤ (220 * Real.sqrt e) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hs' : s ≤ 48400 * e := by nlinarith only [hx, he2, hs2]
  have hys : Real.sqrt e + 25 * Real.sqrt s ≤ 5501 * Real.sqrt e := by
    linarith only [hsqrt]
  have hy0 : 0 ≤ Real.sqrt e + 25 * Real.sqrt s := by positivity
  have hy := pow_le_pow_left₀ hy0 hys 2
  have hiv : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ.le
  have hh : h ≤ κ⁻¹ * (5501 ^ (2 : ℕ) * e) := by
    have hh' := hmass.trans (mul_le_mul_of_nonneg_left hy hiv)
    simpa only [mul_pow, he2] using hh'
  have hi1 : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ).2 hk
  have he' : e ≤ κ⁻¹ * e := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hi1 he
  have he'' := mul_le_mul_of_nonneg_left he' (show (0 : ℝ) ≤ 48400 by norm_num)
  have hnonneg := mul_nonneg hiv he
  nlinarith only [hs', hh, he'', hnonneg]

end Papers.LowTotalDegree.BCSHalting
