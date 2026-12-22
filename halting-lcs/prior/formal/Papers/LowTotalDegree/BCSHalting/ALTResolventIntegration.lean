module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Scalar integration and telescoping in ALT Lemma 3.2. The matrix
identities will supply the differential and short-interval premises. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventIntegration

open MeasureTheory intervalIntegral Set Finset

theorem telescoping_interval (H : ℕ → ℝ → ℝ) (m : ℕ)
    (hjoin : ∀ i < m, H i 1 = H (i + 1) 0) :
    (∑ i ∈ Finset.range m, (H i 1 - H i 0)) = H m 0 - H 0 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => hjoin i (Nat.lt_succ_of_lt hi)),
      hjoin m (Nat.lt_succ_self m)]
    abel

theorem integral_energy_budget (lam : ℝ) (hlam : 0 < lam) (m : ℕ)
    (H D z : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (hjoin : ∀ i < m, H i 1 = H (i + 1) 0)
    (hstart : H 0 0 = 0) (hend : 0 ≤ H m 0)
    (hCont : ∀ i < m, ContinuousOn (H i) (Icc 0 1))
    (hDeriv : ∀ i < m, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (H i) (D i t) t)
    (hInt : ∀ i < m, IntervalIntegrable (D i) volume 0 1)
    (hIntZ : ∀ i < m, IntervalIntegrable (fun t => z i t ^ 2) volume 0 1)
    (hDiff : ∀ i < m, ∀ t ∈ Ioo (0 : ℝ) 1,
      D i t ≤ lam⁻¹ * ε i ^ 2 - (lam / 2) * z i t ^ 2) :
    (∑ i ∈ Finset.range m, ∫ t in (0 : ℝ)..1, z i t ^ 2) ≤
      2 * (lam ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ε i ^ 2) := by
  have hp (i : ℕ) (hi : i < m) :
      H i 1 - H i 0 ≤
        lam⁻¹ * ε i ^ 2 - (lam / 2) * (∫ t in (0 : ℝ)..1, z i t ^ 2) := by
    have hB : IntervalIntegrable (fun t => lam⁻¹ * ε i ^ 2 - (lam / 2) * z i t ^ 2)
        volume 0 1 :=
      intervalIntegrable_const.sub ((hIntZ i hi).const_mul (lam / 2))
    have h := integral_mono_on_of_le_Ioo zero_le_one (hInt i hi) hB (hDiff i hi)
    rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hCont i hi) (hDeriv i hi) (hInt i hi),
      integral_sub intervalIntegrable_const ((hIntZ i hi).const_mul _),
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, sub_zero, one_smul] at h
    exact h
  have hs := Finset.sum_le_sum (s := Finset.range m) (fun i hi => hp i (Finset.mem_range.mp hi))
  rw [telescoping_interval H m hjoin, hstart, sub_zero, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hh : lam / 2 * (∑ i ∈ Finset.range m, ∫ t in (0 : ℝ)..1, z i t ^ 2) ≤
      lam⁻¹ * (∑ i ∈ Finset.range m, ε i ^ 2) := by linarith
  calc
    _ ≤ (lam⁻¹ * (∑ i ∈ Finset.range m, ε i ^ 2)) / (lam / 2) :=
      (le_div_iff₀ (by positivity : 0 < lam / 2)).2 (by rwa [mul_comm])
    _ = _ := by field_simp

theorem early_comparison (lam t z₀ z ε : ℝ) (hlam : 0 < lam)
    (_ht : 0 ≤ t) (ht' : t ≤ lam / 2) (hz₀ : 0 ≤ z₀) (hz : 0 ≤ z) (hε : 0 ≤ ε)
    (h : z₀ ≤ (1 + t / lam) * z + (t / lam) * z₀ + (t / lam ^ 2) * ε) :
    z₀ ≤ 3 * z + lam⁻¹ * ε := by
  have hHalf : t / lam ≤ 1 / 2 := (div_le_iff₀ hlam).2 (by linarith)
  have htlam : t / lam ^ 2 ≤ lam⁻¹ / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hlam)).2
    convert ht' using 1
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hHalf hz, mul_le_mul_of_nonneg_right hHalf hz₀,
    mul_le_mul_of_nonneg_right htlam hε]

theorem short_interval_squared (lam c ε : ℝ) (hlam : 0 < lam) (hc : 0 ≤ c) (_hε : 0 ≤ ε)
    (z : ℝ → ℝ) (_hz : ∀ t ∈ Icc (0 : ℝ) (lam / 2), 0 ≤ z t)
    (hInt : IntervalIntegrable (fun t => z t ^ 2) volume 0 (lam / 2))
    (h : ∀ t ∈ Icc (0 : ℝ) (lam / 2), c ≤ 3 * z t + lam⁻¹ * ε) :
    c ^ 2 ≤ (36 / lam) * (∫ t in (0 : ℝ)..(lam / 2), z t ^ 2) +
      2 * (lam ^ 2)⁻¹ * ε ^ 2 := by
  have hB : IntervalIntegrable (fun t => 18 * z t ^ 2 + 2 * (lam ^ 2)⁻¹ * ε ^ 2)
      volume 0 (lam / 2) := (hInt.const_mul 18).add intervalIntegrable_const
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (lam / 2)) :
      c ^ 2 ≤ 18 * z t ^ 2 + 2 * (lam ^ 2)⁻¹ * ε ^ 2 := by
    have hsq := pow_le_pow_left₀ hc (h t ht) 2
    have hs := sq_nonneg (3 * z t - lam⁻¹ * ε)
    rw [← inv_pow]
    nlinarith
  have hh := integral_mono_on (by positivity : 0 ≤ lam / 2) intervalIntegrable_const hB hPoint
  rw [intervalIntegral.integral_const, integral_add (hInt.const_mul 18) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hh
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < lam / 2)).1
  calc
    _ ≤ 18 * (∫ t in (0 : ℝ)..(lam / 2), z t ^ 2) + (lam / 2) * (2 * (lam ^ 2)⁻¹ * ε ^ 2) := hh
    _ = _ := by field_simp; ring

end Papers.LowTotalDegree.BCSHalting.ALTResolventIntegration
