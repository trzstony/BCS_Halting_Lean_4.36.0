module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Order.Filter.AtTopBot.Floor
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Numerical constants of the operator theorem

Source: `label-free-final.tex` (Theorem 1.1, the "In particular" clause and the closing
contradiction of Section 5) and `label-free-audit.tex` (pages 1, 10, 11), which re-derives the
constants of that proof.

## Main results

* `deficit_le_of_small` — Theorem 1.1, "In particular": `ε ≤ κ_A c⁸` and `ζ ≤ κ_A c²` with
  `κ_A = (2⁻³³ A⁻⁴)⁴` force `2¹⁶ A² √(ε^{1/4} + ζ) ≤ c`.
* `audit_e0_ratio`, `audit_er_ratio`, `audit_mass_deficit` — the three numerical inequalities of
  "Hypothesis (ii), mass" (audit, page 10).
* `competing_pair_gain`, `competing_pair_gain_of_high_mass` — the final arithmetic of the
  competing-pair argument (`7/12 − 1/12 = 1/2`, and `> 53/96` at mass `31/32`).
* `contraction_lt_half` — the contradiction `(1-α)(1-c/4)^r ≤ e^{-rc/4} ≤ e^{-8A} < 1/2`.
* `pauli_slack_tendsto` — the Pauli example: with `k = ⌊s/A⌋`, `x = k/(2s)`,
  `x − A x² → 1/(4A)`, which is the lower bound forced on `ζ`.
-/

@[expose] public section

namespace Papers.LowTotalDegree

open Real Filter Topology

/-- The auxiliary constant `b = 2⁻³³ A⁻⁴` of the audit (page 1). -/
noncomputable def bConst (A : ℝ) : ℝ := 1 / (2 ^ 33 * A ^ 4)

/-- The constant `κ_A = (2⁻³³ A⁻⁴)⁴` of Theorem 1.1. -/
noncomputable def kappa (A : ℝ) : ℝ := bConst A ^ 4

lemma bConst_pos {A : ℝ} (hA : 1 ≤ A) : 0 < bConst A := by
  unfold bConst; positivity

lemma bConst_le_one {A : ℝ} (hA : 1 ≤ A) : bConst A ≤ 1 := by
  unfold bConst
  rw [div_le_one (by positivity)]
  have h1 : (1 : ℝ) ≤ A ^ 4 := one_le_pow₀ hA
  nlinarith

/-- `(2¹⁶ A²)² · 2b = 1`: the identity that makes the threshold exact. -/
lemma sq_mul_two_bConst {A : ℝ} (hA : 1 ≤ A) : (2 ^ 16 * A ^ 2) ^ 2 * (2 * bConst A) = 1 := by
  unfold bConst
  have : (A : ℝ) ≠ 0 := by positivity
  field_simp

/-- Audit, page 1: `ε ≤ b⁴c⁸` and `ζ ≤ b⁴c²` imply `ε^{1/4} + ζ ≤ 2bc²`. -/
theorem small_sum_le {A c ε ζ : ℝ} (hA : 1 ≤ A) (hε0 : 0 ≤ ε)
    (hε : ε ≤ kappa A * c ^ 8) (hζ : ζ ≤ kappa A * c ^ 2) :
    ε ^ (1 / 4 : ℝ) + ζ ≤ 2 * bConst A * c ^ 2 := by
  have hb0 := bConst_pos hA
  have hb1 := bConst_le_one hA
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  -- `ε^{1/4} ≤ b c²`
  have h1 : ε ^ (1 / 4 : ℝ) ≤ bConst A * c ^ 2 := by
    have hpow : kappa A * c ^ 8 = (bConst A * c ^ 2) ^ 4 := by unfold kappa; ring
    have hnn : 0 ≤ bConst A * c ^ 2 := by positivity
    calc ε ^ (1 / 4 : ℝ) ≤ (kappa A * c ^ 8) ^ (1 / 4 : ℝ) :=
          rpow_le_rpow hε0 hε (by norm_num)
      _ = bConst A * c ^ 2 := by
          rw [hpow, ← rpow_natCast, ← rpow_mul hnn]
          norm_num
  -- `ζ ≤ b⁴ c² ≤ b c²`
  have h2 : ζ ≤ bConst A * c ^ 2 := by
    have hb4 : bConst A ^ 4 ≤ bConst A := by
      calc bConst A ^ 4 ≤ bConst A ^ 1 := pow_le_pow_of_le_one hb0.le hb1 (by norm_num)
        _ = bConst A := pow_one _
    calc ζ ≤ kappa A * c ^ 2 := hζ
      _ ≤ bConst A * c ^ 2 := by unfold kappa; exact mul_le_mul_of_nonneg_right hb4 hc2
  linarith

/-- **Theorem 1.1, "In particular" clause.** If `ε ≤ κ_A c⁸` and `ζ ≤ κ_A c²` then the main
bound `2¹⁶ A² √(ε^{1/4} + ζ)` is at most `c`. -/
theorem deficit_le_of_small {A c ε ζ : ℝ} (hA : 1 ≤ A) (hc : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hζ0 : 0 ≤ ζ) (hε : ε ≤ kappa A * c ^ 8) (hζ : ζ ≤ kappa A * c ^ 2) :
    2 ^ 16 * A ^ 2 * √(ε ^ (1 / 4 : ℝ) + ζ) ≤ c := by
  have hsum := small_sum_le hA hε0 hε hζ
  have hK : 0 ≤ 2 ^ 16 * A ^ 2 := by positivity
  have hx : 0 ≤ ε ^ (1 / 4 : ℝ) + ζ := by positivity
  rw [← sqrt_sq hK, ← sqrt_mul (sq_nonneg _), sqrt_le_left hc]
  calc (2 ^ 16 * A ^ 2) ^ 2 * (ε ^ (1 / 4 : ℝ) + ζ)
      ≤ (2 ^ 16 * A ^ 2) ^ 2 * (2 * bConst A * c ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = ((2 ^ 16 * A ^ 2) ^ 2 * (2 * bConst A)) * c ^ 2 := by ring
    _ = c ^ 2 := by rw [sq_mul_two_bConst hA, one_mul]

/-- Audit, page 10: `(2 + √(11/2¹⁴))² < 5`, bounding `e₀/e_*`. -/
theorem audit_e0_ratio : (2 + √(11 / 2 ^ 14)) ^ 2 < 5 := by
  have h : √(11 / 2 ^ 14 : ℝ) < 1 / 32 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have h0 : 0 ≤ √(11 / 2 ^ 14 : ℝ) := sqrt_nonneg _
  nlinarith

/-- Audit, page 10: `5 e⁻¹⁶ + 36/(32 · 2¹⁴) < 2⁻¹²`, bounding `e_r/e_*`. -/
theorem audit_er_ratio : 5 * exp (-16) + 36 / (32 * 2 ^ 14) < (2 : ℝ)⁻¹ ^ 12 := by
  have he1 : (2 : ℝ) ≤ exp 1 := by
    have := add_one_le_exp (1 : ℝ); linarith
  have he16 : (2 : ℝ) ^ 16 ≤ exp 16 := by
    calc (2 : ℝ) ^ 16 ≤ exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) he1 16
      _ = exp 16 := by rw [← exp_nat_mul]; norm_num
  have hpos : 0 < exp 16 := exp_pos 16
  have hneg : exp (-16) = (exp 16)⁻¹ := exp_neg 16
  have hbound : exp (-16) ≤ ((2 : ℝ) ^ 16)⁻¹ := by
    rw [hneg]; exact inv_anti₀ (by norm_num) he16
  have : 5 * exp (-16) ≤ 5 * ((2 : ℝ) ^ 16)⁻¹ := by linarith
  calc 5 * exp (-16) + 36 / (32 * 2 ^ 14)
      ≤ 5 * ((2 : ℝ) ^ 16)⁻¹ + 36 / (32 * 2 ^ 14) := by linarith
    _ < (2 : ℝ)⁻¹ ^ 12 := by norm_num

/-- Audit, page 10: the total mass loss `1/128 + 10/2¹⁰ + 39/2²⁴ < 1/32`. -/
theorem audit_mass_deficit : (1 : ℝ) / 128 + 10 / 2 ^ 10 + 39 / 2 ^ 24 < 1 / 32 := by
  norm_num

/-- Audit, page 10: the restoration estimate `1153/4096 < 1`, so the restored map has energy
strictly below `e_*`. -/
theorem audit_restoration : (1153 : ℝ) / 4096 < 1 := by norm_num

/-- `label-free-final.tex`, Section 2.3, last display: from `r(F) ≥ p(F) − (1 − m(Y))`,
`p(F) > 7/12` and `m(Y) ≥ 11/12`, the competing pair wins: `u(z, x) > 1/2`. -/
theorem competing_pair_gain {u r p m : ℝ} (hu : r ≤ u) (hr : p - (1 - m) ≤ r)
    (hp : 7 / 12 < p) (hm : 11 / 12 ≤ m) : 1 / 2 < u := by
  linarith

/-- The refinement stated after the proof: if `m(Y) ≥ 31/32` then `u(z, x) > 53/96`. -/
theorem competing_pair_gain_of_high_mass {u r p m : ℝ} (hu : r ≤ u) (hr : p - (1 - m) ≤ r)
    (hp : 7 / 12 < p) (hm : 31 / 32 ≤ m) : 53 / 96 < u := by
  linarith

/-- Audit, page 11: the closing contradiction. For `0 ≤ α`, `c ≤ 4`, `A ≥ 1` and a
number of checks `r` with `8A ≤ r c / 4`
(the source also assumes `α ≤ 1` and `c ≥ 0`; neither is needed),
`(1 − α)(1 − c/4)^r ≤ e^{−rc/4} ≤ e^{−8A} < 1/2`. -/
theorem contraction_lt_half {α c A : ℝ} {r : ℕ} (hα0 : 0 ≤ α) (hc4 : c ≤ 4) (hA : 1 ≤ A)
    (hr : 8 * A ≤ r * c / 4) :
    (1 - α) * (1 - c / 4) ^ r < 1 / 2 := by
  have hbase0 : 0 ≤ 1 - c / 4 := by linarith
  have hstep : (1 - c / 4) ^ r ≤ exp (-(r * c / 4)) := by
    calc (1 - c / 4) ^ r ≤ exp (-(c / 4)) ^ r :=
          pow_le_pow_left₀ hbase0 (by have := add_one_le_exp (-(c / 4)); linarith) r
      _ = exp (-(r * c / 4)) := by rw [← exp_nat_mul]; ring_nf
  have hexp : exp (-(r * c / 4)) ≤ exp (-8) :=
    exp_le_exp.mpr (by nlinarith)
  have he8 : exp (-8) < 1 / 2 := by
    have h2 : (2 : ℝ) < exp 8 := by have := add_one_le_exp (8 : ℝ); linarith
    rw [exp_neg, inv_lt_comm₀ (exp_pos 8) (by norm_num)]
    linarith
  have hpow0 : 0 ≤ (1 - c / 4) ^ r := pow_nonneg hbase0 r
  calc (1 - α) * (1 - c / 4) ^ r ≤ 1 * (1 - c / 4) ^ r :=
        mul_le_mul_of_nonneg_right (by linarith) hpow0
    _ ≤ exp (-8) := by linarith
    _ < 1 / 2 := he8

/-- The function `x ↦ x − A x²` evaluated at `x = ⌊s/A⌋ / (2s)`: the lower bound that the list
hypothesis forces on `ζ` for the product `X₁ ⋯ X_k` in the Pauli example. -/
noncomputable def pauliSlack (A : ℝ) (s : ℕ) : ℝ :=
  let x : ℝ := (⌊(s : ℝ) / A⌋₊ : ℝ) / (2 * s)
  x - A * x ^ 2

/-- `label-free-final.tex`, "Why the list condition matters": with `k = ⌊s/A⌋`, the slack
`k/(2s) − A (k/(2s))²` tends to `1/(4A)`, so `liminf ζ ≥ 1/(4A)`. -/
theorem pauli_slack_tendsto {A : ℝ} (hA : 1 ≤ A) :
    Tendsto (pauliSlack A) atTop (𝓝 (1 / (4 * A))) := by
  have hA0 : 0 < A := by linarith
  -- `⌊s/A⌋ / s → 1/A`
  have hfl : Tendsto (fun s : ℕ => (⌊(s : ℝ) / A⌋₊ : ℝ) / s) atTop (𝓝 (1 / A)) := by
    have h1 : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) :=
      tendsto_nat_floor_div_atTop
    have h2 : Tendsto (fun s : ℕ => (s : ℝ) / A) atTop atTop :=
      (tendsto_natCast_atTop_atTop).atTop_div_const hA0
    have h3 := (h1.comp h2).div_const A
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have hs' : (s : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp
  have hx : Tendsto (fun s : ℕ => (⌊(s : ℝ) / A⌋₊ : ℝ) / (2 * s)) atTop
      (𝓝 (1 / (2 * A))) := by
    have := hfl.div_const 2
    convert this using 1
    · funext s; rw [div_div, mul_comm (s : ℝ) 2]
    · field_simp
  have hlim := hx.sub (hx.pow 2 |>.const_mul A)
  have e : (1 / (4 * A) : ℝ) = 1 / (2 * A) - A * (1 / (2 * A)) ^ 2 := by
    field_simp; ring
  rw [e]
  exact hlim

end Papers.LowTotalDegree
