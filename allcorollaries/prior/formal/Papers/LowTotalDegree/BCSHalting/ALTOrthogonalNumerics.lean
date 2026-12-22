module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Explicit parameters for the quantitative covering-family theorem. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTOrthogonalNumerics

theorem parameter_bounds (L : ℝ) (hL : 32 ≤ L) :
    let a := Real.exp (-L / 8)
    let t := L / 16
    let s := Real.exp (-L)
    0 < a ∧ a ≤ 1 / 4 ∧ 1 ≤ t ∧
      2 * s + 16 * Real.exp (4 * t) * √s / a + 64 / √t ≤ 300 / √L ∧
      4 * a ≤ 8 / √L := by
  intro a t s
  have hL₀ : 0 < L := by linarith
  have ha : 0 < a := Real.exp_pos _
  have hT : 1 ≤ t := by dsimp [t]; linarith
  let E := Real.exp (L / 8)
  have hE : 0 < E := Real.exp_pos _
  have hEa : a = E⁻¹ := by unfold a E; rw [show -L / 8 = -(L / 8) by ring, Real.exp_neg]
  have hEa' : L / 8 ≤ E := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
    (by simpa only [add_comm] using Real.add_one_le_exp (L / 8))
  have hAl : a ≤ 8 / L := by
    refine (le_div_iff₀ hL₀).mpr ?_
    have h := mul_le_mul_of_nonneg_left hEa' ha.le
    have hOne : a * E = 1 := by rw [hEa, inv_mul_cancel₀ hE.ne']
    rw [hOne] at h
    linarith
  have hAs : a ≤ 1 / 4 := hAl.trans ((div_le_iff₀ hL₀).mpr (by linarith))
  have hRoot : 0 < √L := Real.sqrt_pos.mpr hL₀
  have hRoot4 : 4 ≤ √L := by
    have hs := Real.sqrt_le_sqrt (show (16 : ℝ) ≤ L by linarith)
    have h16 : √(16 : ℝ) = 4 := by
      convert Real.sqrt_sq (by norm_num : 0 ≤ (4 : ℝ)) using 1; norm_num
    rwa [h16] at hs
  have hAS : a ≤ 2 / √L := by
    refine hAl.trans ?_
    apply (div_le_div_iff₀ hL₀ hRoot).mpr
    have hm := mul_le_mul_of_nonneg_left hRoot4 hRoot.le
    nlinarith [Real.sq_sqrt hL₀.le]
  have hS : s ≤ a := by
    unfold s a
    exact Real.exp_le_exp.mpr (by linarith)
  have hSX : √s = Real.exp (-L / 2) := by
    have hh : s = Real.exp (-L / 2) ^ 2 := by
      unfold s
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [hh, Real.sqrt_sq (Real.exp_pos _).le]
  have hAExp : Real.exp (4 * t) * √s = a * a := by
    rw [hSX, ← Real.exp_add]
    unfold t a
    rw [← Real.exp_add]
    congr 1
    ring
  have hTS : √t = √L / 4 := by
    unfold t
    rw [Real.sqrt_div hL₀.le]
    norm_num
  have haScaled := (le_div_iff₀ hRoot).mp hAS
  have hsScaled := mul_le_mul_of_nonneg_right hS hRoot.le
  have hEnergy : 2 * s + 16 * Real.exp (4 * t) * √s / a + 64 / √t ≤ 300 / √L := by
    have hl : 16 * Real.exp (4 * t) * √s / a = 16 * a := by
      rw [mul_assoc, hAExp]
      field_simp
    have hr : 64 / √t = 256 / √L := by rw [hTS]; ring
    rw [hl, hr]
    apply (le_div_iff₀ hRoot).mpr
    rw [add_mul, add_mul, div_mul_cancel₀ _ hRoot.ne']
    nlinarith only [haScaled, hsScaled]
  refine ⟨ha, hAs, hT, hEnergy, (le_div_iff₀ hRoot).mpr ?_⟩
  nlinarith only [haScaled]

end Papers.LowTotalDegree.BCSHalting.ALTOrthogonalNumerics
