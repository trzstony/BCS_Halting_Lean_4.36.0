module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Floor.Ring
public import Papers.LowTotalDegree.Constants
import Mathlib.Tactic

/-!
# Parameter bookkeeping of the operator proof (revised Sections 3–5)

Source: revised `label-free-final.tex`, Sections 3 ("One cut controls all the errors"),
4 ("Energy decay", "The map between the copies") and 5 ("Closing the proof").

Each operator inequality established in the source is taken here as a real-number hypothesis;
the theorems verify every numerical step that combines them. The parameters are
`e_* = (1 / 2 ^ 10)/A`, `α = 1/128`, `r = 2⌈16A/c⌉`, `ρ = 1 − 1/(2A)`.

## Main results

* `r_bounds` — `32A/c ≤ r ≤ 34A/c` (for `0 < c ≤ A`).
* `budget` — `(eq:budget)`: `r η ≤ 136·2⁻³²/A³ ≤ (1 / 2 ^ 14) e_*/A²`.
* `eta_le_of_cut` — `(eq:cut)`: `η ≤ 4(ε^{1/4}+ζ)/c` from `E(H) ≤ √ε + ε/2`.
* `energy_step`, `energy_convex` — `e(CW) ≤ (1−1/A)e(W) + η` and `(eq:energy)`.
* `energy_iterate` — `e_j ≤ ρ^j e₀ + 36A²η` and the partial sums.
* `twoT_energy` — `2e(T) ≤ 22 r η`.
* `e0_le`, `er_le`, `mass_loss_lt`, `restore_lt` — the four estimates of Section 5.
* `overlap_factor_le` — `(1−α)(1−c/4)^r ≤ e⁻⁸ < 1/2`.
* `one_sub_pow_le` — `1 − x^r ≤ r(1 − x)` on `[0, 1]`.
-/

@[expose] public section

namespace Papers.LowTotalDegree

open Real

/-- The iteration length `r = 2⌈16A/c⌉`. -/
noncomputable def rLen (A c : ℝ) : ℕ := 2 * ⌈16 * A / c⌉₊

/-- `32A/c ≤ r ≤ 34A/c` whenever `0 < c ≤ A`. -/
theorem r_bounds {A c : ℝ} (hc : 0 < c) (hcA : c ≤ A) :
    32 * A / c ≤ rLen A c ∧ (rLen A c : ℝ) ≤ 34 * A / c := by
  have hA : 0 < A := lt_of_lt_of_le hc hcA
  have hx : 0 ≤ 16 * A / c := by positivity
  have h1 := Nat.le_ceil (16 * A / c)
  have h2 := Nat.ceil_lt_add_one hx
  have hge : (2 : ℝ) ≤ 2 * A / c := by
    rw [le_div_iff₀ hc]; linarith
  unfold rLen
  push_cast
  constructor
  · have : 32 * A / c = 2 * (16 * A / c) := by ring
    rw [this]; linarith
  · have : 34 * A / c = 2 * (16 * A / c) + 2 * A / c := by ring
    rw [this]; linarith

/-- **`(eq:budget)`.** With the failure hypothesis `ε^{1/4}+ζ ≤ 2⁻³²A⁻⁴c²`, the cut ratio
`η ≤ 4(ε^{1/4}+ζ)/c` and `r ≤ 34A/c`, one has `rη ≤ 136·2⁻³²/A³ ≤ (1 / 2 ^ 14) e_*/A²`. -/
theorem budget {A c s η r : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (hη0 : 0 ≤ η)
    (hs : s ≤ c ^ 2 / (2 ^ 32 * A ^ 4)) (hη : η ≤ 4 * s / c)
    (hr : r ≤ 34 * A / c) :
    r * η ≤ 136 / (2 ^ 32 * A ^ 3) ∧
      136 / (2 ^ 32 * A ^ 3) ≤ (1 / 2 ^ 14) * ((1 / 2 ^ 10) / A) / A ^ 2 := by
  have hA0 : 0 < A := by linarith
  constructor
  · have hη' : η ≤ 4 * c / (2 ^ 32 * A ^ 4) := by
      calc η ≤ 4 * s / c := hη
        _ ≤ 4 * (c ^ 2 / (2 ^ 32 * A ^ 4)) / c := by gcongr
        _ = 4 * c / (2 ^ 32 * A ^ 4) := by field_simp
    calc r * η ≤ (34 * A / c) * (4 * c / (2 ^ 32 * A ^ 4)) :=
          mul_le_mul hr hη' hη0 (by positivity)
      _ = 136 / (2 ^ 32 * A ^ 3) := by field_simp; ring
  · rw [div_le_iff₀ (by positivity)]
    field_simp
    norm_num

/-- **`(eq:cut)`.** If `ε^{1/4} ≤ 1`, `ζ ≥ 0`, `E(H) ≤ √ε + ε/2`, then
`(√E(H) + 2√ε + 2ζ)/c ≤ 4(ε^{1/4} + ζ)/c`. -/
theorem eta_le_of_cut {ε ζ EH c : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hζ : 0 ≤ ζ) (hc : 0 < c)
    (hEH : EH ≤ √ε + ε / 2) :
    (√EH + 2 * √ε + 2 * ζ) / c ≤ 4 * (ε ^ (1 / 4 : ℝ) + ζ) / c := by
  apply div_le_div_of_nonneg_right _ hc.le
  set q : ℝ := ε ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq]; exact rpow_le_one hε hε1 (by norm_num)
  have hsq : √ε = q ^ 2 := by
    rw [hq, ← rpow_natCast, ← rpow_mul hε, sqrt_eq_rpow]; norm_num
  have hε4 : ε = q ^ 4 := by
    rw [hq, ← rpow_natCast, ← rpow_mul hε]; norm_num
  -- `√E(H) ≤ √(q² + q⁴/2) ≤ (3/2) q`
  have hEH' : √EH ≤ 3 / 2 * q := by
    rw [sqrt_le_left (by positivity)]
    calc EH ≤ √ε + ε / 2 := hEH
      _ = q ^ 2 + q ^ 4 / 2 := by rw [hsq, hε4]
      _ ≤ (3 / 2 * q) ^ 2 := by nlinarith [pow_le_one₀ hq0 hq1 (n := 2), sq_nonneg q]
  have h2 : 2 * √ε ≤ 2 * q := by rw [hsq]; nlinarith
  linarith

/-- Subadditivity of the square root on nonnegative reals. -/
lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [sqrt_le_left (by positivity)]
  nlinarith [sq_sqrt ha, sq_sqrt hb, mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)]

/-- **Energy step.** For `0 < p ≤ 1`, `A ≥ 1`, `ζ, E ≥ 0`, with
`η = (E + √ε + ζ)/p`, the error terms of the check are absorbed:
`ζ/(Ap) + √(ε/(2p)) ≤ η`. -/
theorem check_error_le {A p ε ζ E : ℝ} (hA : 1 ≤ A) (hp : 0 < p) (hp1 : p ≤ 1)
    (hζ : 0 ≤ ζ) (hE : 0 ≤ E) :
    ζ / (A * p) + √(ε / (2 * p)) ≤ (E + √ε + ζ) / p := by
  have h1 : ζ / (A * p) ≤ ζ / p := by
    apply div_le_div_of_nonneg_left hζ hp; nlinarith
  have h2 : √(ε / (2 * p)) ≤ √ε / p := by
    rw [sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * p)]
    apply div_le_div_of_nonneg_left (sqrt_nonneg _) hp
    rw [le_sqrt hp.le (by positivity)]; nlinarith
  have h3 : (E + √ε + ζ) / p = E / p + √ε / p + ζ / p := by ring
  have h4 : 0 ≤ E / p := by positivity
  linarith

/-- **Energy decay, square-root form.** From `e(CW) ≤ (1−1/A)e(W) + η` and
`√e(MW) ≤ √e(CW) + 2√β` with `β ≤ η`, conclude `√e(MW) ≤ ρ√e(W) + 3√η`, `ρ = 1 − 1/(2A)`. -/
theorem energy_sqrt_step {A eW eCW eMW η β : ℝ} (hA : 1 ≤ A) (heW : 0 ≤ eW) (hη : 0 ≤ η)
    (hβ : β ≤ η) (hCW : eCW ≤ (1 - 1 / A) * eW + η)
    (hMW : √eMW ≤ √eCW + 2 * √β) :
    √eMW ≤ (1 - 1 / (2 * A)) * √eW + 3 * √η := by
  have hA0 : 0 < A := by linarith
  have hfac0 : 0 ≤ 1 - 1 / A := by
    have : 1 / A ≤ 1 := by rw [div_le_one hA0]; exact hA
    linarith
  have hroot : √((1 - 1 / A) * eW) ≤ (1 - 1 / (2 * A)) * √eW := by
    rw [sqrt_mul hfac0]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    rw [sqrt_le_left (by
      have : 1 / (2 * A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith)]
    have : (1 - 1 / (2 * A)) ^ 2 = (1 - 1 / A) + (1 / (2 * A)) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg (1 / (2 * A))]
  have hCW' : √eCW ≤ (1 - 1 / (2 * A)) * √eW + √η := by
    calc √eCW ≤ √((1 - 1 / A) * eW + η) := sqrt_le_sqrt hCW
      _ ≤ √((1 - 1 / A) * eW) + √η := sqrt_add_le (by positivity) hη
      _ ≤ _ := by linarith
  have hβ' : √β ≤ √η := sqrt_le_sqrt hβ
  linarith

/-- **`(eq:energy)`.** If `√x ≤ ρ√y + 3√η` with `ρ = 1 − 1/(2A)`, then
`x ≤ ρ y + 18Aη` (convexity of the square, using `3√η = (1−ρ)·6A√η`). -/
theorem energy_convex {A x y η : ℝ} (hA : 1 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) (hη : 0 ≤ η)
    (h : √x ≤ (1 - 1 / (2 * A)) * √y + 3 * √η) :
    x ≤ (1 - 1 / (2 * A)) * y + 18 * A * η := by
  have hA0 : 0 < A := by linarith
  set ρ : ℝ := 1 - 1 / (2 * A) with hρ
  have hρ0 : 0 ≤ ρ := by
    have : 1 / (2 * A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hρ1 : 0 ≤ 1 - ρ := by
    have : 1 - ρ = 1 / (2 * A) := by rw [hρ]; ring
    rw [this]; positivity
  set a := √y
  set b := 6 * A * √η
  have hsplit : ρ * a + 3 * √η = ρ * a + (1 - ρ) * b := by
    simp only [hρ, b]; field_simp; ring
  have hconv : (ρ * a + (1 - ρ) * b) ^ 2 ≤ ρ * a ^ 2 + (1 - ρ) * b ^ 2 := by
    nlinarith [sq_nonneg (a - b), mul_nonneg hρ0 hρ1]
  have hxsq : x = (√x) ^ 2 := (sq_sqrt hx).symm
  have hlhs : (√x) ^ 2 ≤ (ρ * a + 3 * √η) ^ 2 :=
    pow_le_pow_left₀ (sqrt_nonneg _) h 2
  have hb2 : (1 - ρ) * b ^ 2 = 18 * A * η := by
    simp only [hρ, b]; rw [mul_pow, sq_sqrt hη]; field_simp; ring
  have ha2 : a ^ 2 = y := sq_sqrt hy
  rw [hxsq]
  calc (√x) ^ 2 ≤ (ρ * a + 3 * √η) ^ 2 := hlhs
    _ = (ρ * a + (1 - ρ) * b) ^ 2 := by rw [hsplit]
    _ ≤ ρ * a ^ 2 + (1 - ρ) * b ^ 2 := hconv
    _ = ρ * y + 18 * A * η := by rw [ha2, hb2]

/-- **Iterating `(eq:energy)`.** If `e (j+1) ≤ ρ e j + 18Aη` with `ρ = 1 − 1/(2A)`, then
`e j ≤ ρ^j e 0 + 36A²η` and `∑_{j<r} e j ≤ 2A e 0 + 36A² r η`. -/
theorem energy_iterate {A η : ℝ} (hA : 1 ≤ A) (hη : 0 ≤ η) (e : ℕ → ℝ)
    (hstep : ∀ j, e (j + 1) ≤ (1 - 1 / (2 * A)) * e j + 18 * A * η) (he0 : 0 ≤ e 0) :
    (∀ j, e j ≤ (1 - 1 / (2 * A)) ^ j * e 0 + 36 * A ^ 2 * η) ∧
      ∀ r, ∑ j ∈ Finset.range r, e j ≤ 2 * A * e 0 + 36 * A ^ 2 * r * η := by
  have hA0 : 0 < A := by linarith
  set ρ : ℝ := 1 - 1 / (2 * A) with hρ
  have hρ0 : 0 ≤ ρ := by
    have : 1 / (2 * A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hρ1 : ρ < 1 := by
    have : 0 < 1 / (2 * A) := by positivity
    rw [hρ]; linarith
  have hfix : ρ * (36 * A ^ 2 * η) + 18 * A * η = 36 * A ^ 2 * η := by
    rw [hρ]; field_simp; ring
  have hpt : ∀ j, e j ≤ ρ ^ j * e 0 + 36 * A ^ 2 * η := by
    intro j
    induction j with
    | zero =>
      have : 0 ≤ 36 * A ^ 2 * η := by positivity
      simp only [pow_zero, one_mul]; linarith
    | succ j ih =>
      calc e (j + 1) ≤ ρ * e j + 18 * A * η := hstep j
        _ ≤ ρ * (ρ ^ j * e 0 + 36 * A ^ 2 * η) + 18 * A * η := by gcongr
        _ = ρ ^ (j + 1) * e 0 + (ρ * (36 * A ^ 2 * η) + 18 * A * η) := by ring
        _ = ρ ^ (j + 1) * e 0 + 36 * A ^ 2 * η := by rw [hfix]
  refine ⟨hpt, fun r => ?_⟩
  have hgeom : ∑ j ∈ Finset.range r, ρ ^ j ≤ 2 * A := by
    have hne : ρ ≠ 1 := ne_of_lt hρ1
    rw [geom_sum_eq hne]
    have h1ρ : 1 - ρ = 1 / (2 * A) := by rw [hρ]; ring
    have hpow0 : 0 ≤ ρ ^ r := pow_nonneg hρ0 r
    rw [div_le_iff_of_neg (by linarith)]
    have : (2 * A) * (ρ - 1) = -1 := by
      rw [show ρ - 1 = -(1 - ρ) by ring, h1ρ]; field_simp
    nlinarith
  calc ∑ j ∈ Finset.range r, e j
      ≤ ∑ j ∈ Finset.range r, (ρ ^ j * e 0 + 36 * A ^ 2 * η) := Finset.sum_le_sum fun j _ => hpt j
    _ = (∑ j ∈ Finset.range r, ρ ^ j) * e 0 + 36 * A ^ 2 * r * η := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]; ring
    _ ≤ 2 * A * e 0 + 36 * A ^ 2 * r * η := by gcongr

/-- `1 − x^r ≤ r(1 − x)` for `x ∈ [0, 1]` (used for `id − T ⪯ r(id − 𝒟)`). -/
theorem one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) :
    1 - x ^ r ≤ r * (1 - x) := by
  have := one_add_mul_le_pow (a := x - 1) (by linarith) r
  rw [show 1 + (x - 1) = x by ring] at this
  have h2 : x ^ r ≤ 1 := pow_le_one₀ hx0 hx1
  nlinarith

/-- **`2e(T) ≤ 22 r η`** (Section 4, "The map between the copies"), from
`2e(T) ≤ 2β + r(2e(Z) − β)`, `√e(Z) ≤ 3√η`, `0 ≤ β ≤ η`, `r ≥ 1`. -/
theorem twoT_energy {r eT eZ β η : ℝ} (hr : 1 ≤ r) (hβ0 : 0 ≤ β) (hβ : β ≤ η) (heZ : 0 ≤ eZ)
    (hZ : √eZ ≤ 3 * √η) (hT : 2 * eT ≤ 2 * β + r * (2 * eZ - β)) : 2 * eT ≤ 22 * r * η := by
  have hη : 0 ≤ η := le_trans hβ0 hβ
  have hZ' : eZ ≤ 9 * η := by
    have := pow_le_pow_left₀ (sqrt_nonneg _) hZ 2
    rw [sq_sqrt heZ, mul_pow, sq_sqrt hη] at this; linarith
  nlinarith

/-- **`e₀ ≤ 5e_*`** (Section 5). From `√e₀ ≤ 2√e_* + √(e(T))`, `2e(T) ≤ 22rη` and
`rη ≤ (1 / 2 ^ 14)e_*`. -/
theorem e0_le {e0 eT rη es : ℝ} (hes : 0 ≤ es) (he0 : 0 ≤ e0)
    (h0 : √e0 ≤ 2 * √es + √eT) (hT : 2 * eT ≤ 22 * rη) (hb : rη ≤ (1 / 2 ^ 14) * es) :
    e0 ≤ 5 * es := by
  have hT' : eT ≤ 11 / 2 ^ 14 * es := by nlinarith
  have hsT : √eT ≤ √(11 / 2 ^ 14) * √es := by
    rw [← sqrt_mul (by norm_num)]; exact sqrt_le_sqrt hT'
  have hsum : √e0 ≤ (2 + √(11 / 2 ^ 14)) * √es := by linarith
  have hsq := pow_le_pow_left₀ (sqrt_nonneg _) hsum 2
  rw [sq_sqrt he0, mul_pow, sq_sqrt hes] at hsq
  have := audit_e0_ratio
  nlinarith

/-- **`e_r ≤ (1 / 2 ^ 12)e_*`** (Section 5). From `e_r ≤ ρ^r e₀ + 36A²η`, `ρ^r ≤ e⁻¹⁶`,
`e₀ ≤ 5e_*`, `r ≥ 32` and `rη ≤ (1 / 2 ^ 14)e_*/A²`. -/
theorem er_le {A er e0 η r es ρr : ℝ} (hA : 1 ≤ A) (hes : 0 ≤ es) (he0 : 0 ≤ e0)
    (hρr : ρr ≤ exp (-16)) (h : er ≤ ρr * e0 + 36 * A ^ 2 * η)
    (he0' : e0 ≤ 5 * es) (hr : 32 ≤ r) (hη0 : 0 ≤ η) (hb : r * η ≤ (1 / 2 ^ 14) * es / A ^ 2) :
    er ≤ (1 / 2 ^ 12) * es := by
  have hA0 : 0 < A := by linarith
  have hη : 36 * A ^ 2 * η ≤ 36 / (32 * 2 ^ 14) * es := by
    have h1 : A ^ 2 * (r * η) ≤ (1 / 2 ^ 14) * es := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < A ^ 2)).mp hb; linarith
    have h2 : 32 * (A ^ 2 * η) ≤ A ^ 2 * (r * η) := by
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg A) hη0) (sub_nonneg.mpr hr)]
    have : A ^ 2 * η ≤ (1 / 2 ^ 14) * es / 32 := by linarith
    calc 36 * A ^ 2 * η = 36 * (A ^ 2 * η) := by ring
      _ ≤ 36 * ((1 / 2 ^ 14) * es / 32) := by gcongr
      _ = 36 / (32 * 2 ^ 14) * es := by ring
  have h1 : ρr * e0 ≤ exp (-16) * (5 * es) :=
    mul_le_mul hρr he0' he0 (exp_pos _).le
  have := audit_er_ratio
  have h2 : (5 * exp (-16) + 36 / (32 * 2 ^ 14)) * es ≤ (2 : ℝ)⁻¹ ^ 12 * es :=
    mul_le_mul_of_nonneg_right this.le hes
  have h3 : (2 : ℝ)⁻¹ ^ 12 = 1 / 2 ^ 12 := by norm_num
  nlinarith

/-- `ρ^r ≤ e⁻¹⁶` for `ρ = 1 − 1/(2A)` and `r ≥ 32A`. -/
theorem rho_pow_le {A : ℝ} (hA : 1 ≤ A) {r : ℕ} (hr : 32 * A ≤ r) :
    (1 - 1 / (2 * A)) ^ r ≤ exp (-16) := by
  have hA0 : 0 < A := by linarith
  have hb0 : 0 ≤ 1 - 1 / (2 * A) := by
    have : 1 / (2 * A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  calc (1 - 1 / (2 * A)) ^ r ≤ exp (-(1 / (2 * A))) ^ r :=
        pow_le_pow_left₀ hb0 (by have := add_one_le_exp (-(1 / (2 * A))); linarith) r
    _ = exp (-(r / (2 * A))) := by rw [← exp_nat_mul]; ring_nf
    _ ≤ exp (-16) := by
        apply exp_le_exp.mpr
        have : 16 ≤ (r : ℝ) / (2 * A) := by rw [le_div_iff₀ (by positivity)]; linarith
        linarith

/-- **Mass loss `1 − m(Y) < 1/32`** (Section 5). With `α = 1/128`, `β ≤ η`,
`e_* = (1 / 2 ^ 10)/A`, `∑_{j<r} e_j ≤ 2A e₀ + 36A²rη`, `e₀ ≤ 5e_*`, `rη ≤ 2⁻²⁴/A³`. -/
theorem mass_loss_lt {A rβ rη S e0 loss : ℝ} (hA : 1 ≤ A) (hrβ : rβ ≤ rη)
    (hloss : loss ≤ 1 / 128 + 3 * rβ + S) (hS : S ≤ 2 * A * e0 + 36 * A ^ 2 * rη)
    (he0 : e0 ≤ 5 * ((1 / 2 ^ 10) / A)) (hb : rη ≤ 136 / (2 ^ 32 * A ^ 3)) : loss < 1 / 32 := by
  have hA0 : 0 < A := by linarith
  have h1 : 2 * A * e0 ≤ 10 / 2 ^ 10 := by
    calc 2 * A * e0 ≤ 2 * A * (5 * ((1 / 2 ^ 10) / A)) := by gcongr
      _ = 10 / 2 ^ 10 := by field_simp; norm_num
  have hA3 : 1 ≤ A ^ 3 := one_le_pow₀ hA
  have hrη : rη ≤ 136 / 2 ^ 32 := by
    calc rη ≤ 136 / (2 ^ 32 * A ^ 3) := hb
      _ ≤ 136 / (2 ^ 32 * 1) := by gcongr
      _ = 136 / 2 ^ 32 := by ring
  have h2 : 36 * A ^ 2 * rη ≤ 36 * 136 / 2 ^ 32 := by
    have : A ^ 2 * rη ≤ 136 / 2 ^ 32 := by
      calc A ^ 2 * rη ≤ A ^ 2 * (136 / (2 ^ 32 * A ^ 3)) := by gcongr
        _ = 136 / 2 ^ 32 / A := by field_simp
        _ ≤ 136 / 2 ^ 32 := div_le_self (by norm_num) hA
    linarith
  nlinarith

/-- **Restoration `e(Y + Θ) < e_*`** (Section 5). From
`e(Y+Θ) ≤ e_r + α⁻¹(√β + 2√e_r)²`, `α = 1/128`, `e_r ≤ (1 / 2 ^ 12)e_*` and `β ≤ (1 / 2 ^ 12)e_*`:
`e(Y+Θ) ≤ (1 + 9·128)(1 / 2 ^ 12)e_* < e_*` for `e_* > 0`. -/
theorem restore_lt {eYT er β es : ℝ} (hes : 0 < es)
    (h : eYT ≤ er + 128 * (√β + 2 * √er) ^ 2) (her : er ≤ (1 / 2 ^ 12) * es)
    (hβ : β ≤ (1 / 2 ^ 12) * es) :
    eYT ≤ (1 + 9 * 128) * (1 / 2 ^ 12) * es ∧ eYT < es := by
  have hs1 : √β ≤ √((1 / 2 ^ 12) * es) := sqrt_le_sqrt hβ
  have hs2 : √er ≤ √((1 / 2 ^ 12) * es) := sqrt_le_sqrt her
  have hsq : (√β + 2 * √er) ^ 2 ≤ 9 * ((1 / 2 ^ 12) * es) := by
    have h3 : √β + 2 * √er ≤ 3 * √((1 / 2 ^ 12) * es) := by linarith
    have := pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow, sq_sqrt (by positivity)] at this; linarith
  constructor <;> nlinarith

/-- **The overlap factor** (Section 5). With `α = 1/128`, `0 ≤ c ≤ 4` and `rc/4 ≥ 8`,
`(1−α)(1−c/4)^r ≤ e⁻⁸ < 1/2`. -/
theorem overlap_factor_le {c : ℝ} {r : ℕ} (hc4 : c ≤ 4) (hr : 8 ≤ r * c / 4) :
    (1 - 1 / 128) * (1 - c / 4) ^ r ≤ exp (-8) ∧ exp (-8 : ℝ) < 1 / 2 := by
  have hbase0 : 0 ≤ 1 - c / 4 := by linarith
  have hpow : (1 - c / 4) ^ r ≤ exp (-(r * c / 4)) := by
    calc (1 - c / 4) ^ r ≤ exp (-(c / 4)) ^ r :=
          pow_le_pow_left₀ hbase0 (by have := add_one_le_exp (-(c / 4)); linarith) r
      _ = exp (-(r * c / 4)) := by rw [← exp_nat_mul]; ring_nf
  have hexp : exp (-(r * c / 4)) ≤ exp (-8) := exp_le_exp.mpr (by linarith)
  have hpow0 : 0 ≤ (1 - c / 4) ^ r := pow_nonneg hbase0 r
  refine ⟨?_, ?_⟩
  · calc (1 - 1 / 128) * (1 - c / 4) ^ r ≤ 1 * (1 - c / 4) ^ r := by gcongr; norm_num
      _ ≤ exp (-8) := by linarith
  · have h2 : (2 : ℝ) < exp 8 := by have := add_one_le_exp (8 : ℝ); linarith
    rw [exp_neg, inv_lt_comm₀ (exp_pos 8) (by norm_num)]
    linarith

/-- **The contradiction** (Section 5). If `½N ≤ N(ℒΛ) ≤ e⁻⁸ N` then `N ≤ 0`. -/
theorem contradiction {N NL : ℝ} (h1 : N / 2 ≤ NL) (h2 : NL ≤ exp (-8) * N) : N ≤ 0 := by
  have he : exp (-8 : ℝ) < 1 / 2 := (overlap_factor_le (c := 4) (r := 8) le_rfl
    (by norm_num)).2
  nlinarith [exp_pos (-8 : ℝ)]

/-- `rc/4 ≥ 8A ≥ 8` for `r = 2⌈16A/c⌉`, `c > 0`, `A ≥ 1`. -/
theorem r_mul_c_ge {A c : ℝ} (hA : 1 ≤ A) (hc : 0 < c) : 8 ≤ (rLen A c : ℝ) * c / 4 := by
  have hx := Nat.le_ceil (16 * A / c)
  unfold rLen
  push_cast
  have : 16 * A ≤ (⌈16 * A / c⌉₊ : ℝ) * c := by
    rw [div_le_iff₀ hc] at hx; linarith
  nlinarith

end Papers.LowTotalDegree
