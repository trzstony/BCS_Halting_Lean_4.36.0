module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Tactic

/-! The exact contraction rate of the lazy spectral smoothing argument. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.SmoothingSpectral

section
variable {A : Type} [CStarAlgebra A] [NormOneClass A] [PartialOrder A] [StarOrderedRing A]

theorem complement_power_norm (B : A) (hB : 0 ≤ B) (hB1 : ‖B‖ ≤ 1) (k : ℕ) :
    ‖1 - B ^ k‖ ≤ 1 := by
  have hn := CStarAlgebra.pow_nonneg B k hB
  have hnorm : ‖B ^ k‖ ≤ 1 :=
    (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hB1)
  have hle := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hn).mp hnorm
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr hle)).mpr (sub_le_self _ hn)

omit [NormOneClass A] [PartialOrder A] [StarOrderedRing A] in
theorem power_split (T P B : A) (hsum : T = P + B) (hPP : P * P = P)
    (hBP : B * P = 0) (hPB : P * B = 0) (n : ℕ) (h : 0 < n) : T ^ n = P + B ^ n := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simpa only [Nat.zero_add, pow_one] using hsum
    | succ n ih =>
      have hh := ih (by omega)
      rw [pow_succ, hh, hsum, add_mul, mul_add, mul_add, hPP]
      have hz : B ^ (n + 1) * P = 0 := by rw [pow_succ, mul_assoc, hBP, mul_zero]
      rw [hz, zero_add]
      simp only [hPB, add_zero, pow_succ]

theorem power_difference (T P B : A) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hsum : T = P + B) (hPP : P * P = P) (hBP : B * P = 0) (hPB : P * B = 0)
    (hB : 0 ≤ B) (hgap : B ≤ algebraMap ℝ A r) (j k : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
    ‖T ^ j - T ^ k‖ ≤ r ^ j := by
  have hk : 0 < k := hj.trans_le hjk
  rw [power_split T P B hsum hPP hBP hPB j hj,
    power_split T P B hsum hPP hBP hPB k hk, add_sub_add_left_eq_sub]
  have hnorm := (CStarAlgebra.norm_le_iff_le_algebraMap B hr₀ hB).mpr hgap
  have hprod : B ^ j - B ^ k = B ^ j * (1 - B ^ (k - j)) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hjk]
  rw [hprod]
  calc
    _ ≤ ‖B ^ j‖ * ‖1 - B ^ (k - j)‖ := norm_mul_le _ _
    _ ≤ ‖B ^ j‖ * 1 :=
      mul_le_mul_of_nonneg_left (complement_power_norm B hB (hnorm.trans hr₁) _) (norm_nonneg _)
    _ ≤ r ^ j := by
      rw [mul_one]
      exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm _)

end
end Papers.LowTotalDegree.BCSHalting.SmoothingSpectral
