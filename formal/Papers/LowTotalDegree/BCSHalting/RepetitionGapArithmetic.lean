module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Rat.Floor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section
set_option linter.style.whitespace false
namespace Papers.LowTotalDegree.BCSHalting.RepetitionGapArithmetic

/-- The answer alphabets may grow with the input. Absorb a computable
upper bound on their product into the already input-dependent gap. -/
theorem gap_absorbs_alphabet (g δ N M : ℝ)
    (hg : 0 < g) (hgδ : g ≤ δ) (hδ : δ ≤ 1)
    (hN : 1 ≤ N) (hNM : N ≤ M) :
    (g / M)^13 ≤ δ^13 / (δ + Real.log N) := by
  have hM : 1 ≤ M := hN.trans hNM
  have hMp : 0 < M := by linarith
  have hden : 0 < δ + Real.log N := by linarith [Real.log_nonneg hN]
  have hle : δ + Real.log N ≤ M := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < N by linarith)]
  have hM13 : M ≤ M^13 := by
    calc
      M = M^12 * M / M^12 := by field_simp
      _ ≤ M^12 * M := by
        apply div_le_self (by positivity)
        exact one_le_pow₀ hM
      _ = M^13 := by ring
  rw [div_pow]
  apply div_le_div₀ (pow_nonneg (hg.trans_le hgδ).le 13) (pow_le_pow_left₀ hg.le hgδ 13) hden
  exact hle.trans hM13

/-- A repetition count computed using a positive rational weakening of the
gap suffices for the revised Fourier estimate. Here the ceiling algorithm
need only supply its numerical lower-bound specification. -/
theorem repeated_value_lt (v c C g δ N M : ℝ) (k : ℕ)
    (hc : 0 < C) (hCc : C ≤ c) (hg : 0 < g) (hgδ : g ≤ δ) (hδ : δ ≤ 1)
    (hN : 1 ≤ N) (hNM : N ≤ M)
    (hk : 28 / (C * (g / M)^13) ≤ (k : ℝ))
    (hv : v ≤ Real.exp (-(c * (δ^13 / (δ + Real.log N)) * (k : ℝ)))) :
    v < 1 / 1000000 := by
  have hM : 0 < M := by linarith
  have hcoef : 0 < C * (g / M)^13 := by positivity
  have hk' := (div_le_iff₀ hcoef).mp hk
  have hweak := gap_absorbs_alphabet g δ N M hg hgδ hδ hN hNM
  have hcoef' : C * (g / M)^13 ≤ c * (δ^13 / (δ + Real.log N)) :=
    mul_le_mul hCc hweak (by positivity) (hc.trans_le hCc).le
  have h28 : 28 ≤ c * (δ^13 / (δ + Real.log N)) * (k : ℝ) := by
    rw [mul_comm] at hk'
    exact hk'.trans (mul_le_mul_of_nonneg_right hcoef' (by positivity))
  have hexp : Real.exp (-28) ≤ (1/2 : ℝ)^28 := by
    rw [show (-28 : ℝ) = (28 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le _
  exact (hv.trans ((Real.exp_le_exp.mpr (by linarith)).trans hexp)).trans_lt (by norm_num)

/-- The constant can be fixed once as rational data, below both the imported
universal constant and 1/2. It is not recomputed from each input. -/
theorem exists_rational_constant (c : ℝ) (hc : 0 < c) :
    ∃ C : ℚ, 0 < (C : ℝ) ∧ (C : ℝ) ≤ c ∧ (C : ℝ) ≤ 1/2 := by
  obtain ⟨C,hpos,hsmall⟩ := exists_rat_btwn (lt_min hc (by norm_num : (0 : ℝ) < 1/2))
  exact ⟨C,hpos,(hsmall.trans_le (min_le_left ..)).le,(hsmall.trans_le (min_le_right ..)).le⟩

/-- Executable repetition count, using only rational arithmetic. -/
def count (C g : ℚ) (M : ℕ) : ℕ :=
  Int.ceil (28 / (C * (g / (M : ℚ))^13)) |>.toNat

theorem count_spec (C g : ℚ) (M : ℕ) (hC : 0 < C) (hg : 0 < g) (hM : 0 < M) :
    0 < count C g M ∧
      28 / ((C : ℝ) * ((g : ℝ) / (M : ℝ))^13) ≤ (count C g M : ℝ) := by
  let q : ℚ := 28 / (C * (g / (M : ℚ))^13)
  have hq : 0 < q := by dsimp [q]; positivity
  have hi : 0 < ⌈q⌉ := Int.ceil_pos.mpr hq
  have hk : (count C g M : ℤ) = ⌈q⌉ := Int.toNat_of_nonneg hi.le
  constructor
  · exact_mod_cast (show (0 : ℤ) < (count C g M : ℤ) from hk ▸ hi)
  · have hh : q ≤ (⌈q⌉ : ℚ) := Int.le_ceil _
    rw [← hk, Int.cast_natCast] at hh
    exact_mod_cast hh

end Papers.LowTotalDegree.BCSHalting.RepetitionGapArithmetic
