module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen
public import Papers.LowTotalDegree.Closing
import Mathlib.Tactic

/-!
# Parameter bookkeeping of the quantum proof in `tensor-stability` (revised Sections 2–7)

Source: revised `tensor-stability.tex`, Sections 2 ("The reduction for codes"), 4 ("A first word
measurement"), 5 ("A constant-accuracy decoder suffices"), 6 ("Projective measurements on the
original spaces") and 7 ("Three further tests").

As in `Closing.lean`, each operator or probabilistic inequality established in the source is
taken here as a real-number hypothesis, and the theorems check every numerical step that combines
them, up to the constants stated in the source.

## Main results

* `R_of_friedl_sudan` — Section 2: a decoding bound `4u` below loss `0.01` gives `R = 100`.
* `subspace_chi_le` — Corollary 7.1: `d q^{k-1}/(q^k − 1) ≤ d/(q − 1)`.
* `spec_list_bound`, `spec_commutator`, `linear_slack` — the arithmetic of Lemma 4.1
  (`lem:spec`) and of its "Optional linear slack" (`A = 8`, `ζ = 1400e`).
* `first_deficit_le`, `wrong_symbol_cost`, `first_word_error` — Proposition 4.2, tracial case:
  `2²⁰√((64e)^{1/4}+16√e) ≤ 2²³e^{1/8}` and the error `2²⁶(1+R)e^{1/8}`.
* `sqrt_mul_sub_min_le`, `sum_tail_w`, `sum_pi_eq` — the spectral decomposition in the
  general-state part of Proposition 4.2.
* `first_general` — Proposition 4.2, general states: `K₀ = 2²⁷(1+R)` via Jensen.
* `filter_error` — Lemma 5.1, second half of `(eq:filter)`: `e_X(F') ≤ ¾e_X(F) + 60δ`.
* `iter_bounds` — `(eq:iter)`: `s ≤ (3/4)^k r + 240δ`, `h(F) ≤ 8r + (480k + 4k²)δ`.
* `residual_le` — `(eq:res)`: `(2√δ + 2√s)² ≤ 8(δ + s)`.
* `eD_le`, `closing_estimate`, `r_le_K1` — "Closing the estimate": `r ≤ K₁δ`.
* `block_constants` — the proof of Theorem 2.1 (`th:block`): all three bounds with
  `K_R = 256(1 + K₁)`.
* `bit_constants` — Corollary 7.2: `(12K_R + 9)δ`.
* `diag_event_ge`, `diag_constants`, `diag_lower` — Corollary 7.3.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Tensor

open Real Finset

/-! ### Basic inequalities -/

/-- `(a + b)² ≤ (3/2)a² + 3b²`, used at the end of Lemma 5.1. -/
lemma add_sq_le_three (a b : ℝ) : (a + b) ^ 2 ≤ 3 / 2 * a ^ 2 + 3 * b ^ 2 := by
  nlinarith [sq_nonneg (a / 2 - b)]

/-- The chain bound behind `(eq:distance)`: `(√a + √b + √c)² ≤ 3(a + b + c)`. -/
lemma chain3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (√a + √b + √c) ^ 2 ≤ 3 * (a + b + c) := by
  nlinarith [sq_sqrt ha, sq_sqrt hb, sq_sqrt hc, sq_nonneg (√a - √b), sq_nonneg (√b - √c),
    sq_nonneg (√a - √c)]

/-- Squaring a triangle bound: `x ≤ √a + √b` gives `x² ≤ (√a + √b)²` for `x ≥ 0`. -/
lemma sq_le_of_le_sqrt_add {x a b : ℝ} (hx : 0 ≤ x) (h : x ≤ √a + √b) :
    x ^ 2 ≤ (√a + √b) ^ 2 :=
  pow_le_pow_left₀ hx h 2

/-- `u ↦ √(u² + s)` is `1`-Lipschitz: `√((a + t)² + s) ≤ √(a² + s) + t` for `a, t, s ≥ 0`. -/
lemma sqrt_sq_add_le {a t s : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    √((a + t) ^ 2 + s) ≤ √(a ^ 2 + s) + t := by
  have h0 : 0 ≤ √(a ^ 2 + s) := sqrt_nonneg _
  have h1 : a ≤ √(a ^ 2 + s) := by
    rw [le_sqrt ha (by positivity)]; linarith
  rw [sqrt_le_left (by positivity)]
  nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + s)]

/-! ### Section 2: the classical input -/

/-- **`R = 100`** (Section 2, "Specialization to lines"). If loss `u < 0.01` gives distance at
most `4u`, and distance is at most `1` in any case, then distance `≤ 100u` for all `u ≥ 0`. -/
theorem R_of_friedl_sudan {u dist : ℝ} (hu : 0 ≤ u) (h1 : dist ≤ 1)
    (hfs : u < 1 / 100 → dist ≤ 4 * u) : dist ≤ 100 * u := by
  by_cases h : u < 1 / 100
  · have := hfs h; linarith
  · linarith [not_lt.mp h]

/-- **Corollary 7.1** (uniform affine `k`-spaces). The local agreement parameter
`d q^{k-1}/(q^k − 1)` is at most `d/(q − 1)` for `q ≥ 2`, `k ≥ 1`. -/
theorem subspace_chi_le {d q : ℝ} (hd : 0 ≤ d) (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) :
    d * q ^ (k - 1) / (q ^ k - 1) ≤ d / (q - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hqj : 1 ≤ q ^ j := one_le_pow₀ (by linarith)
  have hden : 0 < q ^ (j + 1) - 1 := by
    rw [pow_succ]; nlinarith
  rw [div_le_div_iff₀ hden (by linarith)]
  rw [pow_succ]
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hqj)]

/-! ### Section 4: Lemma 4.1 (`lem:spec`) -/

/-- **Lemma 4.1, the commutator.** Comparing the two orders of `R_iR_{i'}` with a telescoping
cost `√(4t²e) = 4√e` for `t = 2` on each side gives mean squared commutator `≤ 64e`. -/
theorem spec_commutator {c x y e : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c)
    (htri : c ≤ x + y) (hx2 : x ^ 2 ≤ 4 * 2 ^ 2 * e) (hy2 : y ^ 2 ≤ 4 * 2 ^ 2 * e) :
    c ^ 2 ≤ 64 * e := by
  have hs : √(16 * e) = 4 * √e := by
    rw [show (16 : ℝ) * e = 4 ^ 2 * e by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have hx' : x ≤ 4 * √e := by
    rw [← hs]; exact le_sqrt_of_sq_le (by linarith)
  have hy' : y ≤ 4 * √e := by
    rw [← hs]; exact le_sqrt_of_sq_le (by linarith)
  have : c ≤ 8 * √e := by linarith
  have := pow_le_pow_left₀ hc this 2
  rw [mul_pow, sq_sqrt he] at this; linarith

/-- **Lemma 4.1, the list bound.** With `S₀ = ∑⟨W_a,W_a⟩`, `S₁ = ∑⟨W_a,LW_a⟩ ≥ 0`,
`S₂ = ∑‖LW_a‖²`, `U = id − 2L` gives `∑⟨W_a,UW_a⟩ = S₀ − 2S₁` and `∑⟨W_a,U²W_a⟩ = S₀ − 4S₁ + 4S₂`.
If the list form of `U − U² − χ(id − U)` is at most `(4(1+χ)+8)√e` and `χ ≤ 1/2`, then
`S₁ ≤ 4S₂ + 16√e`. -/
theorem spec_list_bound {χ e S₀ S₁ S₂ SU SU2 : ℝ} (hχ : χ ≤ 1 / 2)
    (hS₁ : 0 ≤ S₁) (hU : SU = S₀ - 2 * S₁) (hU2 : SU2 = S₀ - 4 * S₁ + 4 * S₂)
    (h : SU - SU2 - χ * (S₀ - SU) ≤ (4 * (1 + χ) + 8) * √e) :
    S₁ ≤ 4 * S₂ + 16 * √e := by
  have hse := sqrt_nonneg e
  subst hU hU2
  nlinarith [mul_nonneg (sub_nonneg.mpr hχ) hS₁,
    mul_nonneg (sub_nonneg.mpr hχ) hse]

/-- **Lemma 4.1, "Optional linear slack".** Let `D_t, D̃_t ≥ 0` with
`|D₁ − D̃₁| ≤ 2√2√e`, `|D₂ − D̃₂| ≤ 4√2√e`, `D̃₂² ≤ (1+χ)D̃₁²` (`χ ≤ 1/2`), `D₁² = 2S₁` and
`D₂² = 2D₁² − 4S₂`. Then `D₂ ≤ √(3/2) D₁ + 10√e`, `D₂² ≤ (7/4)D₁² + 700e`, and the list hypothesis
holds with `A = 8`, `ζ = 1400e`: `S₁ ≤ 8S₂ + 1400e`. -/
theorem linear_slack {χ e D₁ D₂ E₁ E₂ S₁ S₂ : ℝ} (he : 0 ≤ e) (hχ : χ ≤ 1 / 2)
    (hD₂ : 0 ≤ D₂) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (h1 : |D₁ - E₁| ≤ 2 * √2 * √e) (h2 : |D₂ - E₂| ≤ 4 * √2 * √e)
    (hE : E₂ ^ 2 ≤ (1 + χ) * E₁ ^ 2) (hS₁ : D₁ ^ 2 = 2 * S₁) (hS₂ : D₂ ^ 2 = 2 * D₁ ^ 2 - 4 * S₂) :
    D₂ ≤ √(3 / 2) * D₁ + 10 * √e ∧ D₂ ^ 2 ≤ 7 / 4 * D₁ ^ 2 + 700 * e ∧
      S₁ ≤ 8 * S₂ + 1400 * e := by
  have hse := sqrt_nonneg e
  have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs32 : √(3 / 2) ^ 2 = 3 / 2 := sq_sqrt (by norm_num)
  have hs2b : √2 ≤ 3 / 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have hs32b : √(3 / 2) ≤ 5 / 4 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have hs32p : 0 ≤ √(3 / 2) := sqrt_nonneg _
  -- `D̃₂ ≤ √(3/2) D̃₁`
  have hE₂ : E₂ ≤ √(3 / 2) * E₁ := by
    have : E₂ ^ 2 ≤ (√(3 / 2) * E₁) ^ 2 := by
      rw [mul_pow, hs32]; nlinarith [sq_nonneg E₁]
    exact (pow_le_pow_iff_left₀ hE₂ (by positivity) (by norm_num)).mp this
  have hd1 := (abs_le.mp h1).1
  have hd2 := (abs_le.mp h2).2
  -- `2√3 + 4√2 ≤ 10`, written as `√(3/2)·2√2 + 4√2 ≤ 10`
  have hcoef : √(3 / 2) * (2 * √2) + 4 * √2 ≤ 10 := by
    have : √(3 / 2) * √2 = √3 := by
      rw [← sqrt_mul (by norm_num)]; norm_num
    have h3 : √3 ≤ 7 / 4 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have h2' : √2 ≤ 1.415 := by rw [sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hA : D₂ ≤ √(3 / 2) * D₁ + 10 * √e := by
    have : E₁ ≤ D₁ + 2 * √2 * √e := by linarith
    have h' : √(3 / 2) * E₁ ≤ √(3 / 2) * (D₁ + 2 * √2 * √e) :=
      mul_le_mul_of_nonneg_left this hs32p
    have hc' : (√(3 / 2) * (2 * √2) + 4 * √2) * √e ≤ 10 * √e :=
      mul_le_mul_of_nonneg_right hcoef hse
    nlinarith
  -- weighted Cauchy–Schwarz with weight `t = 1/6`
  have hB : D₂ ^ 2 ≤ 7 / 4 * D₁ ^ 2 + 700 * e := by
    have hsq := pow_le_pow_left₀ hD₂ hA 2
    have hcs : (√(3 / 2) * D₁ + 10 * √e) ^ 2 ≤ 7 / 6 * (√(3 / 2) * D₁) ^ 2 + 7 * (10 * √e) ^ 2 := by
      nlinarith [sq_nonneg (√(3 / 2) * D₁ - 6 * (10 * √e))]
    rw [mul_pow, mul_pow, hs32, sq_sqrt he] at hcs
    nlinarith
  refine ⟨hA, hB, ?_⟩
  nlinarith

/-! ### Section 4: Proposition 4.2 (`prop:first`), tracial case -/

/-- **Proposition 4.2, the deficit.** With `A = 4` the deficit bound `2¹⁶A²√(ε^{1/4}+ζ)` of
Theorem A.1, at `ε = 64e`, `ζ = 16√e`, is at most `2²³e^{1/8}` for `0 ≤ e ≤ 1`. -/
theorem first_deficit_le {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) :
    2 ^ 16 * (4 : ℝ) ^ 2 * √((64 * e) ^ (1 / 4 : ℝ) + 16 * √e) ≤ 2 ^ 23 * e ^ (1 / 8 : ℝ) := by
  set q : ℝ := e ^ (1 / 8 : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := rpow_le_one he he1 (by norm_num)
  have he8 : e = q ^ 8 := by rw [hq, ← rpow_natCast, ← rpow_mul he]; norm_num
  have hsqe : √e = q ^ 4 := by
    rw [hq, ← rpow_natCast, ← rpow_mul he, sqrt_eq_rpow]; norm_num
  set x : ℝ := (64 * e) ^ (1 / 4 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx4 : x ^ 4 = 64 * e := by
    rw [hx, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have hxle : x ≤ 3 * q ^ 2 := by
    have : x ^ 4 ≤ (3 * q ^ 2) ^ 4 := by
      rw [hx4, he8]; nlinarith [pow_nonneg hq0 8]
    exact (pow_le_pow_iff_left₀ hx0 (by positivity) (by norm_num)).mp this
  have hroot : √(x + 16 * √e) ≤ 8 * q := by
    rw [sqrt_le_left (by positivity), hsqe]
    have : q ^ 4 ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1 (by norm_num)
    nlinarith [sq_nonneg q]
  calc 2 ^ 16 * (4 : ℝ) ^ 2 * √(x + 16 * √e) ≤ 2 ^ 16 * 4 ^ 2 * (8 * q) := by gcongr
    _ = 2 ^ 23 * q := by ring

/-- **A wrong symbol costs `1/4`** (Proposition 4.2). Distinct symbols are at sign distance `1/2`.
If `f_w(x)` minimizes the distance to `w(x,·)`, the triangle inequality between the true string,
`w(x,·)` and the minimizer shows the true string is at distance `≥ 1/4` from `w(x,·)`. -/
theorem wrong_symbol_cost {dgf dgw dwf : ℝ} (htri : dgf ≤ dgw + dwf) (hmin : dwf ≤ dgw)
    (h : dgf = 1 / 2) : 1 / 4 ≤ dgw := by
  linarith

/-- **Proposition 4.2, tracial case.** Bob's sign error is at most `2e + 2²³e^{1/8}`, the symbol
error is at most `4` times the sign error, and decoding by `(eq:classical)` costs a factor
`1 + R`: the word error is at most `2²⁶(1+R)e^{1/8}` for `0 ≤ e ≤ 1`. -/
theorem first_word_error {e R sgn u err : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hR : 0 ≤ R)
    (hsgn : sgn ≤ 2 * e + 2 ^ 23 * e ^ (1 / 8 : ℝ)) (hu : u ≤ 4 * sgn)
    (herr : err ≤ (1 + R) * u) : err ≤ 2 ^ 26 * (1 + R) * e ^ (1 / 8 : ℝ) := by
  have hq : e ≤ e ^ (1 / 8 : ℝ) := by
    set q : ℝ := e ^ (1 / 8 : ℝ) with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := rpow_le_one he he1 (by norm_num)
    have he8 : e = q ^ 8 := by rw [hq, ← rpow_natCast, ← rpow_mul he]; norm_num
    rw [he8]; exact pow_le_of_le_one hq0 hq1 (by norm_num)
  have hu' : u ≤ 2 ^ 26 * e ^ (1 / 8 : ℝ) := by nlinarith
  calc err ≤ (1 + R) * u := herr
    _ ≤ (1 + R) * (2 ^ 26 * e ^ (1 / 8 : ℝ)) := by gcongr
    _ = 2 ^ 26 * (1 + R) * e ^ (1 / 8 : ℝ) := by ring

/-! ### Section 4: Proposition 4.2, general states -/

/-- The pointwise estimate `√(λ_kλ_l) − min(λ_k,λ_l) ≤ √λ_k |√λ_k − √λ_l|`, and the left side is
nonnegative. -/
theorem sqrt_mul_sub_min_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ √(a * b) - min a b ∧ √(a * b) - min a b ≤ √a * |√a - √b| := by
  have hab : √(a * b) = √a * √b := sqrt_mul ha b
  have hsa := sq_sqrt ha
  have hsb := sq_sqrt hb
  have h0a := sqrt_nonneg a
  have h0b := sqrt_nonneg b
  rw [hab]
  rcases le_total a b with h | h
  · have hs : √a ≤ √b := sqrt_le_sqrt h
    rw [min_eq_left h, abs_of_nonpos (by linarith)]
    constructor <;> nlinarith
  · have hs : √b ≤ √a := sqrt_le_sqrt h
    rw [min_eq_right h, abs_of_nonneg (by linarith)]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hs)]

/-- The mixture coefficient (Proposition 4.2, general states). With eigenvalues `λ` decreasing,
`λ_D = 0` and `w_j = λ_j − λ_{j+1}` (indices from `0`), the weights of the projections containing
both coordinates `k, l` sum to `∑_{j ≥ max(k,l)} w_j = min(λ_k, λ_l)`. -/
theorem sum_tail_w (lam : ℕ → ℝ) (hanti : Antitone lam) {D : ℕ} (hD : lam D = 0) {k l : ℕ}
    (hk : k ≤ D) (hl : l ≤ D) :
    ∑ j ∈ Ico (max k l) D, (lam j - lam (j + 1)) = min (lam k) (lam l) := by
  have hm : max k l ≤ D := max_le hk hl
  rw [Finset.sum_Ico_eq_sum_range]
  have := Finset.sum_range_sub' (fun i => lam (max k l + i)) (D - max k l)
  simp only [Nat.add_sub_cancel' hm] at this
  rw [show (∑ i ∈ range (D - max k l), (lam (max k l + i) - lam (max k l + i + 1))) =
      ∑ i ∈ range (D - max k l), (lam (max k l + i) - lam (max k l + (i + 1))) by
    simp only [add_assoc]]
  rw [this, hD, sub_zero, add_zero, hanti.map_max]

/-- `∑_j π_j = 1` (Proposition 4.2): with `π_j = (j+1)w_j`, `λ_D = 0`, `∑_{j<D} π_j = ∑_{j<D} λ_j`,
which is `tr X² = 1`. -/
theorem sum_pi_eq (lam : ℕ → ℝ) {D : ℕ} (hD : lam D = 0) :
    ∑ j ∈ range D, ((j : ℝ) + 1) * (lam j - lam (j + 1)) = ∑ j ∈ range D, lam j := by
  have key : ∀ n, ∑ j ∈ range n, ((j : ℝ) + 1) * (lam j - lam (j + 1)) =
      ∑ j ∈ range n, lam j - n * lam n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ]; push_cast; ring
  rw [key, hD, mul_zero, sub_zero]

/-- **Proposition 4.2, general states.** If the mixture weights `π_j ≥ 0` sum to one, the tracial
losses satisfy `∑π_j e_j ≤ δ/2 + √δ` with `0 ≤ δ ≤ 1`, and on each tracial vector the word error
is at most `2²⁶(1+R)e_j^{1/8}`, then the mean error is at most `K₀δ^{1/16}`, `K₀ = 2²⁷(1+R)`. -/
theorem first_general {ι : Type*} (t : Finset ι) (wt e err : ι → ℝ) {δ R : ℝ} (hR : 0 ≤ R)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hwt : ∀ j ∈ t, 0 ≤ wt j) (hwt1 : ∑ j ∈ t, wt j = 1)
    (he : ∀ j ∈ t, 0 ≤ e j) (hmean : ∑ j ∈ t, wt j * e j ≤ δ / 2 + √δ)
    (herr : ∀ j ∈ t, err j ≤ 2 ^ 26 * (1 + R) * e j ^ (1 / 8 : ℝ)) :
    ∑ j ∈ t, wt j * err j ≤ 2 ^ 27 * (1 + R) * δ ^ (1 / 16 : ℝ) := by
  -- Jensen for the concave map `x ↦ x^{1/8}`
  have hJ : ∑ j ∈ t, wt j * e j ^ (1 / 8 : ℝ) ≤ (∑ j ∈ t, wt j * e j) ^ (1 / 8 : ℝ) := by
    have := (concaveOn_rpow (p := 1 / 8) (by norm_num) (by norm_num)).le_map_sum hwt hwt1
      (p := e) (fun j hj => Set.mem_Ici.mpr (he j hj))
    simpa only [smul_eq_mul] using this
  set m := ∑ j ∈ t, wt j * e j with hm
  have hm0 : 0 ≤ m := sum_nonneg fun j hj => mul_nonneg (hwt j hj) (he j hj)
  -- `(δ/2 + √δ)^{1/8} ≤ 2δ^{1/16}`
  set x : ℝ := δ ^ (1 / 16 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := rpow_le_one hδ hδ1 (by norm_num)
  have hδx : δ = x ^ 16 := by rw [hx, ← rpow_natCast, ← rpow_mul hδ]; norm_num
  have hsδ : √δ = x ^ 8 := by
    rw [hx, ← rpow_natCast, ← rpow_mul hδ, sqrt_eq_rpow]; norm_num
  have hroot : m ^ (1 / 8 : ℝ) ≤ 2 * x := by
    set y := m ^ (1 / 8 : ℝ) with hy
    have hy0 : 0 ≤ y := by positivity
    have hy8 : y ^ 8 = m := by rw [hy, ← rpow_natCast, ← rpow_mul hm0]; norm_num
    have : y ^ 8 ≤ (2 * x) ^ 8 := by
      rw [hy8, mul_pow]
      have h16 : x ^ 16 ≤ x ^ 8 := pow_le_pow_of_le_one hx0 hx1 (by norm_num)
      have : m ≤ 2 * x ^ 8 := by rw [hsδ, hδx] at hmean; linarith
      nlinarith [pow_nonneg hx0 8]
    exact (pow_le_pow_iff_left₀ hy0 (by positivity) (by norm_num)).mp this
  have hK : 0 ≤ 2 ^ 26 * (1 + R) := by positivity
  calc ∑ j ∈ t, wt j * err j ≤ ∑ j ∈ t, wt j * (2 ^ 26 * (1 + R) * e j ^ (1 / 8 : ℝ)) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (herr j hj) (hwt j hj)
    _ = 2 ^ 26 * (1 + R) * ∑ j ∈ t, wt j * e j ^ (1 / 8 : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ ≤ 2 ^ 26 * (1 + R) * (2 * x) := by gcongr; exact hJ.trans hroot
    _ = 2 ^ 27 * (1 + R) * δ ^ (1 / 16 : ℝ) := by rw [hx]; ring

/-! ### Section 5: Lemma 5.1 and `(eq:iter)` -/

/-- **Lemma 5.1, `(eq:filter)`, second half.** From
`√e_X(F') ≤ √(χe_X(F)) + √(8δ) + √(2δ)` and `χ ≤ 1/2`: `e_X(F') ≤ ¾e_X(F) + 60δ`
(in fact `+ 54δ`). -/
theorem filter_error {χ e e' δ : ℝ} (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1 / 2) (he : 0 ≤ e) (he' : 0 ≤ e')
    (hδ : 0 ≤ δ) (h : √e' ≤ √(χ * e) + √(8 * δ) + √(2 * δ)) : e' ≤ 3 / 4 * e + 60 * δ := by
  have h8 : √(8 * δ) = 2 * √2 * √δ := by
    rw [show (8 : ℝ) * δ = 2 ^ 2 * 2 * δ by norm_num, sqrt_mul (by positivity),
      sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  have h2 : √(2 * δ) = √2 * √δ := sqrt_mul (by norm_num) δ
  have hb : √(8 * δ) + √(2 * δ) = 3 * √2 * √δ := by rw [h8, h2]; ring
  have hsq := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  rw [sq_sqrt he', add_assoc, hb] at hsq
  have h3 := add_sq_le_three (√(χ * e)) (3 * √2 * √δ)
  rw [sq_sqrt (by positivity), mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt hδ] at h3
  nlinarith [mul_le_mul_of_nonneg_right hχ he]

/-- The cost `8δ` of replacing `S` by `T` in Lemma 5.1: inserting `XB_{x,a}` and using
`(eq:AB)` twice, `(√(2δ) + √(2δ))² = 8δ`. -/
theorem filter_swap_cost {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (h : c ≤ √(2 * δ) + √(2 * δ)) :
    c ^ 2 ≤ 8 * δ := by
  have := pow_le_pow_left₀ hc h 2
  nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * δ)]

/-- **`(eq:iter)`.** Let `s j = e_X(F_j)` and `h j = h(F_j)` along `k` filtering steps from a
complete minimizer (`s 0 = r`, `h 0 = 0`). If `s (j+1) ≤ ¾ s j + 60δ` and
`√h(j+1) ≤ √(h j + s j) + √(2δ)`, then `s k ≤ (3/4)^k r + 240δ` and
`h k ≤ 8r + (480k + 4k²)δ`. -/
theorem iter_bounds {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (s h : ℕ → ℝ) (hs0 : s 0 = r)
    (hh0 : h 0 = 0) (hs : ∀ j, 0 ≤ s j) (hh : ∀ j, 0 ≤ h j)
    (hsstep : ∀ j, s (j + 1) ≤ 3 / 4 * s j + 60 * δ)
    (hhstep : ∀ j, √(h (j + 1)) ≤ √(h j + s j) + √(2 * δ)) (k : ℕ) :
    s k ≤ (3 / 4) ^ k * r + 240 * δ ∧ h k ≤ 8 * r + (480 * k + 4 * k ^ 2) * δ := by
  have hspt : ∀ j, s j ≤ (3 / 4) ^ j * r + 240 * δ := by
    intro j
    induction j with
    | zero => rw [hs0]; simp; linarith
    | succ j ih =>
      calc s (j + 1) ≤ 3 / 4 * s j + 60 * δ := hsstep j
        _ ≤ 3 / 4 * ((3 / 4) ^ j * r + 240 * δ) + 60 * δ := by gcongr
        _ = (3 / 4) ^ (j + 1) * r + 240 * δ := by ring
  set c := √(2 * δ) with hc
  have hc0 : 0 ≤ c := sqrt_nonneg _
  -- `√h j ≤ √(∑_{i<j} s i) + j c`
  have hroot : ∀ j, √(h j) ≤ √(∑ i ∈ range j, s i) + j * c := by
    intro j
    induction j with
    | zero => simp [hh0]
    | succ j ih =>
      have hS : 0 ≤ ∑ i ∈ range j, s i := sum_nonneg fun i _ => hs i
      have ha := sqrt_nonneg (∑ i ∈ range j, s i)
      have hjc : 0 ≤ (j : ℝ) * c := by positivity
      have hhj : h j ≤ (√(∑ i ∈ range j, s i) + j * c) ^ 2 := by
        rw [← sq_sqrt (hh j)]; exact pow_le_pow_left₀ (sqrt_nonneg _) ih 2
      calc √(h (j + 1)) ≤ √(h j + s j) + c := hhstep j
        _ ≤ √((√(∑ i ∈ range j, s i) + j * c) ^ 2 + s j) + c := by
            gcongr
        _ ≤ √(√(∑ i ∈ range j, s i) ^ 2 + s j) + j * c + c := by
            gcongr; exact sqrt_sq_add_le ha hjc (hs j)
        _ = √(∑ i ∈ range (j + 1), s i) + ((j + 1 : ℕ) : ℝ) * c := by
            rw [sq_sqrt hS, sum_range_succ]; push_cast; ring
  refine ⟨hspt k, ?_⟩
  have hsum : ∑ i ∈ range k, s i ≤ 4 * r + 240 * k * δ := by
    have hgeom : ∑ i ∈ range k, (3 / 4 : ℝ) ^ i ≤ 4 := by
      rw [geom_sum_eq (by norm_num)]
      have : 0 ≤ (3 / 4 : ℝ) ^ k := by positivity
      rw [div_le_iff_of_neg (by norm_num)]; linarith
    calc ∑ i ∈ range k, s i ≤ ∑ i ∈ range k, ((3 / 4) ^ i * r + 240 * δ) :=
          sum_le_sum fun i _ => hspt i
      _ = (∑ i ∈ range k, (3 / 4 : ℝ) ^ i) * r + 240 * k * δ := by
          rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ 4 * r + 240 * k * δ := by gcongr
  have hS : 0 ≤ ∑ i ∈ range k, s i := sum_nonneg fun i _ => hs i
  have hsq := pow_le_pow_left₀ (sqrt_nonneg _) (hroot k) 2
  rw [sq_sqrt (hh k)] at hsq
  have hcs : (√(∑ i ∈ range k, s i) + k * c) ^ 2 ≤ 2 * (∑ i ∈ range k, s i) + 2 * (k * c) ^ 2 := by
    nlinarith [sq_nonneg (√(∑ i ∈ range k, s i) - k * c), sq_sqrt hS]
  have hc2 : (k * c) ^ 2 = 2 * k ^ 2 * δ := by
    rw [mul_pow, hc, sq_sqrt (by positivity)]; ring
  nlinarith

/-! ### Section 5: the residual vector and the closing estimate -/

/-- **`(eq:res)`.** `(2√δ + 2√s)² ≤ 8(δ + s)`. -/
theorem residual_le {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) : (2 * √δ + 2 * √s) ^ 2 ≤ 8 * (δ + s) := by
  nlinarith [sq_sqrt hδ, sq_sqrt hs, sq_nonneg (√δ - √s)]

/-- The merging constant of Lemma 5.2 for two vectors with `a = (1, 1)`:
`((1+√2)·√2)² = 2(1+√2)² ≤ 12`. -/
theorem merge_const_le : 2 * (1 + √2) ^ 2 ≤ 12 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hb : √2 ≤ 1.415 := by rw [sqrt_le_left (by norm_num)]; norm_num
  nlinarith [sqrt_nonneg 2]

/-- **The residual measurement** ("Closing the estimate"). If `w > 0` and `δ_D ≤ ξw` the
fixed-accuracy hypothesis gives `e_D(J) ≤ θw`; any complete `J` has `e_D(J) ≤ w`. Either way
`e_D(J) ≤ θw + δ_D/ξ`. -/
theorem eD_le {θ ξ w δD eD : ℝ} (hθ : 0 ≤ θ) (hξ : 0 < ξ) (hw : 0 ≤ w) (hδD : 0 ≤ δD)
    (hacc : 0 < w → δD ≤ ξ * w → eD ≤ θ * w) (hcomp : eD ≤ w) : eD ≤ θ * w + δD / ξ := by
  have h1 : 0 ≤ δD / ξ := by positivity
  rcases hw.lt_or_eq with hw | hw
  · by_cases hcase : δD ≤ ξ * w
    · have := hacc hw hcase; linarith
    · have hcase := not_le.mp hcase
      have : w < δD / ξ := by rw [lt_div_iff₀ hξ]; linarith
      nlinarith
  · rw [← hw] at hcomp ⊢; linarith

/-- **"Closing the estimate", first display.** Optimality `r ≤ e_X(H)`, the merging bound
`e_X(H) ≤ 2(1+√2)²(s + e_D(J))`, `e_D(J) ≤ θw + δ_D/ξ`, `w ≤ h(F)` and `(eq:res)` give
`r ≤ 12((1 + 8/ξ)s + θh(F) + 8δ/ξ)`. -/
theorem closing_estimate {r eX s eD θ w h δD δ ξ : ℝ} (hξ : 0 < ξ) (hθ : 0 ≤ θ) (hs : 0 ≤ s)
    (heD0 : 0 ≤ eD) (hr : r ≤ eX) (hmerge : eX ≤ 2 * (1 + √2) ^ 2 * (s + eD))
    (heD : eD ≤ θ * w + δD / ξ) (hwh : w ≤ h) (hres : δD ≤ 8 * (δ + s)) :
    r ≤ 12 * ((1 + 8 / ξ) * s + θ * h + 8 * δ / ξ) := by
  have hc := merge_const_le
  have h1 : eD ≤ θ * h + 8 * (δ + s) / ξ := by
    have : δD / ξ ≤ 8 * (δ + s) / ξ := by gcongr
    nlinarith
  have hpos : 0 ≤ s + eD := by linarith
  have h2 : eX ≤ 12 * (s + eD) := by nlinarith
  have h3 : 12 * (s + eD) ≤ 12 * ((1 + 8 / ξ) * s + θ * h + 8 * δ / ξ) := by
    have : s + eD ≤ (1 + 8 / ξ) * s + θ * h + 8 * δ / ξ := by
      have : 8 * (δ + s) / ξ = 8 / ξ * s + 8 * δ / ξ := by ring
      linarith
    linarith
  linarith

/-- The constant `K₁ = 24[240(1 + 8/ξ) + θ(480k + 4k²) + 8/ξ]`. -/
noncomputable def K1 (θ ξ : ℝ) (k : ℕ) : ℝ :=
  24 * (240 * (1 + 8 / ξ) + θ * (480 * k + 4 * k ^ 2) + 8 / ξ)

/-- **`r ≤ K₁δ`** ("Closing the estimate"). Combine the closing estimate with `(eq:iter)`, the
choice `12(1 + 8/ξ)(3/4)^k ≤ 1/4` and `12·8θ = 1/4` (`θ = 1/384`). -/
theorem r_le_K1 {r s h δ ξ : ℝ} {k : ℕ} (hr : 0 ≤ r) (hξ : 0 < ξ)
    (hclose : r ≤ 12 * ((1 + 8 / ξ) * s + 1 / 384 * h + 8 * δ / ξ))
    (hs : s ≤ (3 / 4) ^ k * r + 240 * δ) (hh : h ≤ 8 * r + (480 * k + 4 * k ^ 2) * δ)
    (hk : 12 * (1 + 8 / ξ) * (3 / 4) ^ k ≤ 1 / 4) : r ≤ K1 (1 / 384) ξ k * δ := by
  unfold K1
  have hξ' : 0 ≤ 8 / ξ := by positivity
  have h1 : 12 * ((1 + 8 / ξ) * s) ≤ 12 * (1 + 8 / ξ) * ((3 / 4) ^ k * r + 240 * δ) := by
    have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 12 * (1 + 8 / ξ)); linarith
  have h2 : 12 * (1 + 8 / ξ) * (3 / 4) ^ k * r ≤ 1 / 4 * r := mul_le_mul_of_nonneg_right hk hr
  have h3 : 8 * δ / ξ = 8 / ξ * δ := by ring
  nlinarith

/-- The least `k` in "Closing the estimate" exists: `12(1 + 8/ξ)(3/4)^k ≤ 1/4` for some `k`. -/
theorem exists_k (ξ : ℝ) : ∃ k : ℕ, 12 * (1 + 8 / ξ) * (3 / 4 : ℝ) ^ k ≤ 1 / 4 := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (4 * (12 * (1 + |8 / ξ|))) by
    positivity) (show (3 / 4 : ℝ) < 1 by norm_num)
  refine ⟨k, ?_⟩
  have hpos : 0 < 12 * (1 + |8 / ξ|) := by positivity
  have hle : 12 * (1 + 8 / ξ) ≤ 12 * (1 + |8 / ξ|) := by linarith [le_abs_self (8 / ξ)]
  have h0 : 0 ≤ (3 / 4 : ℝ) ^ k := by positivity
  calc 12 * (1 + 8 / ξ) * (3 / 4 : ℝ) ^ k ≤ 12 * (1 + |8 / ξ|) * (3 / 4) ^ k := by gcongr
    _ ≤ 12 * (1 + |8 / ξ|) * (1 / (4 * (12 * (1 + |8 / ξ|)))) := by gcongr
    _ = 1 / 4 := by field_simp

/-! ### Section 6: proof of Theorem 2.1 (`th:block`) -/

/-- **The rounding costs** (proof of Theorem 2.1). With `Pr[P ≠ Q] = v`, defects
`D_P + D_Q ≤ 2v` by `(eq:distance)`, and rounding costs `√(2D_P)`, `√(2D_Q)` (Lemma 6.1):
`(√v + √(2D_P))² ≤ 9v` and `(√v + √(2D_P) + √(2D_Q))² ≤ 16v`. -/
theorem rounding_costs {v DP DQ : ℝ} (hv : 0 ≤ v) (hP : 0 ≤ DP) (hQ : 0 ≤ DQ)
    (hdef : DP + DQ ≤ 2 * v) :
    (√v + √(2 * DP)) ^ 2 ≤ 9 * v ∧ (√v + √(2 * DQ)) ^ 2 ≤ 9 * v ∧
      (√v + √(2 * DP) + √(2 * DQ)) ^ 2 ≤ 16 * v := by
  have hv' := sq_sqrt hv
  have hP' := sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * DP)
  have hQ' := sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * DQ)
  have hsv := sqrt_nonneg v
  have hsP := sqrt_nonneg (2 * DP)
  have hsQ := sqrt_nonneg (2 * DQ)
  -- `√(2D_P) ≤ 2√v`
  have hPle : √(2 * DP) ≤ 2 * √v := by
    rw [sqrt_le_left (by positivity), mul_pow, hv']; linarith
  have hQle : √(2 * DQ) ≤ 2 * √v := by
    rw [sqrt_le_left (by positivity), mul_pow, hv']; linarith
  -- `√(2D_P) + √(2D_Q) ≤ √(8v) = 2√2 √v`
  have hPQ : (√(2 * DP) + √(2 * DQ)) ^ 2 ≤ 8 * v := by
    nlinarith [sq_nonneg (√(2 * DP) - √(2 * DQ))]
  have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hb : √2 ≤ 1.415 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have hPQ' : √(2 * DP) + √(2 * DQ) ≤ 2 * √2 * √v := by
    have : 0 ≤ 2 * √2 * √v := by positivity
    have h8 : (2 * √2 * √v) ^ 2 = 8 * v := by rw [mul_pow, mul_pow, hs2, hv']; ring
    nlinarith [sq_nonneg (√(2 * DP) + √(2 * DQ) - 2 * √2 * √v)]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have : √v + √(2 * DP) + √(2 * DQ) ≤ (1 + 2 * √2) * √v := by linarith
    have h0 : 0 ≤ √v + √(2 * DP) + √(2 * DQ) := by positivity
    have := pow_le_pow_left₀ h0 this 2
    rw [mul_pow, hv'] at this
    nlinarith [sqrt_nonneg 2]

/-- **The constant `K_R = 256(1 + K₁)`** (proof of Theorem 2.1). With `r₀ ≤ K₁δ`, `v ≤ 4r₀`, and
the three chains `Pr[P'(x) ≠ y] ≤ 3(9v + r₀ + δ)`, `Pr[P' ≠ Q'] ≤ 16v`,
`Pr[g ≠ Q'|_S] ≤ 2·3(r₀ + 10v)`, all three errors are at most `256(1 + K₁)δ`. -/
theorem block_constants {K₁ δ r₀ v e₁ e₂ e₃ : ℝ} (hδ : 0 ≤ δ) (hr₀ : 0 ≤ r₀)
    (hr : r₀ ≤ K₁ * δ) (hv : v ≤ 4 * r₀) (h₁ : e₁ ≤ 3 * (9 * v + r₀ + δ)) (h₂ : e₂ ≤ 16 * v)
    (h₃ : e₃ ≤ 2 * (3 * (r₀ + 10 * v))) :
    e₁ ≤ 256 * (1 + K₁) * δ ∧ e₂ ≤ 256 * (1 + K₁) * δ ∧ e₃ ≤ 256 * (1 + K₁) * δ := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-! ### Section 7: further tests -/

/-- **Corollary 7.2** (one-bit answers). The pretty good measurement has sign error `≤ 2δ`, and
distinct symbols are at sign distance `1/2`, so `Pr[y ≠ a] ≤ 4δ`. Theorem 1.1 at loss `4δ` gives
bounds `4K_Rδ`; the chain `σ(P(x)), σ(y), σ(g(x)), b` gives `(12K_R + 9)δ`. -/
theorem bit_constants {K δ py e₁ e₂ e₃ f₁ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hpy : py / 2 ≤ 2 * δ) (he₁ : e₁ ≤ K * py) (he₂ : e₂ ≤ K * py) (he₃ : e₃ ≤ K * py)
    (hf₁ : f₁ ≤ 3 * (e₁ + 2 * δ + δ)) :
    py ≤ 4 * δ ∧ f₁ ≤ (12 * K + 9) * δ ∧ e₂ ≤ (12 * K + 9) * δ ∧ e₃ ≤ (12 * K + 9) * δ := by
  have hpy' : py ≤ 4 * δ := by linarith
  have hKpy : K * py ≤ 4 * K * δ := by nlinarith
  refine ⟨hpy', ?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg hK hδ]

/-- **Corollary 7.3**: the event "Alice gets the line, Bob the point, `i = m`, `v ≠ 0`" has
probability `(1 − q^{-m})/(3m) ≥ 1/(6m)` when `q^m ≥ 2`. -/
theorem diag_event_ge {Q m : ℝ} (hQ : 2 ≤ Q) (hm : 0 < m) :
    1 / (6 * m) ≤ (1 - 1 / Q) / (3 * m) := by
  have : 1 / Q ≤ 1 / 2 := by gcongr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Corollary 7.3, the constants.** With `L = 6K_R mδ` (`m ≥ 1`), check losses `≤ 3δ`, the
chains give `9δ + 6L` and `36δ + 21L`, and doubling for whole lines gives
`2(36δ + 21L) ≤ (72 + 252K_R)mδ`; the smaller bounds are dominated as well. -/
theorem diag_constants {K m δ L e₁ e₂ e₃ : ℝ} (hK : 0 ≤ K) (hm : 1 ≤ m) (hδ : 0 ≤ δ)
    (hL : L = 6 * K * m * δ) (he₁ : e₁ ≤ 3 * (3 * δ + L + L))
    (he₂ : e₂ ≤ 3 * (3 * δ + (9 * δ + 6 * L) + L)) (he₃ : e₃ ≤ 2 * e₂) :
    e₁ ≤ 9 * δ + 6 * L ∧ e₂ ≤ 36 * δ + 21 * L ∧ e₃ ≤ (72 + 252 * K) * m * δ ∧
      L ≤ (72 + 252 * K) * m * δ ∧ e₁ ≤ (72 + 252 * K) * m * δ := by
  subst hL
  have h0 : 0 ≤ K * m * δ := by positivity
  have hmδ : δ ≤ m * δ := by nlinarith
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩ <;> nlinarith

/-- **Corollary 7.3, lower bound.** Agreement with any degree-`d` polynomial is at most
`(d+1)/q ≤ 1/4` for `q ≥ 4(d+1)`, so the mixed strategy (weight `p`) forces error `≥ 3p/4`. -/
theorem diag_lower {d q p agree : ℝ} (hd : 0 ≤ d) (hq : 4 * (d + 1) ≤ q) (hp : 0 ≤ p)
    (hagree : agree ≤ (d + 1) / q) : 3 / 4 * p ≤ p * (1 - agree) := by
  have hq0 : 0 < q := by linarith
  have : (d + 1) / q ≤ 1 / 4 := by rw [div_le_iff₀ hq0]; linarith
  nlinarith

end Papers.LowTotalDegree.Tensor
