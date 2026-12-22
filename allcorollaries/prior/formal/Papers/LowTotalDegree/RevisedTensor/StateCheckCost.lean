module

public import Papers.LowTotalDegree.RevisedTensor.EnvelopeCost
import Mathlib.Tactic

/-! Trace cost of the state-preserving check and its two-sided disturbance. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N A Q : Type*} [Fintype N] [Fintype A] [Fintype Q] [DecidableEq N]

theorem checkEnvelope_weighted_cost
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hK1 : ∀ x, ∑ a, K x a * K x a = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) (ht : (X * X).trace.re = 1) :
    (∑ x, p x * (checkEnvelope (K x) (X * X) - X * X).trace.re) ≤
      2 * √(∑ x, p x * ∑ a, rectSquare (K x a * X - X * K x a)) := by
  classical
  let U (x : Q) (a : A) := K x a * X
  let V (x : Q) (a : A) := X * K x a
  let D (x : Q) := checkChannel (K x) (X * X) - X * X
  have hD (x : Q) : (D x).IsHermitian :=
    (checkChannel_psd (K x) (hK x)
      (by simpa only [hX.eq] using Matrix.posSemidef_conjTranspose_mul_self X)).isHermitian.sub
      (by unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_mul, hX.eq])
  choose P hP hPc hPP hPD using fun x => positive_part_witness (hD x)
  have hU (x : Q) : ∑ a, (U x a)ᴴ * U x a = X * X := by
    simp only [U, Matrix.conjTranspose_mul, (hK x _).eq, hX.eq, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (K x _) (K x _) X, ← Matrix.sum_mul, ← Matrix.mul_sum,
      hK1, Matrix.one_mul]
  have hV (x : Q) : ∑ a, V x a * (V x a)ᴴ = X * X := by
    simpa only [U, V, Matrix.conjTranspose_mul, (hK x _).eq, hX.eq] using hU x
  have hU1 (x : Q) : ∑ a, rectSquare (U x a) = 1 := by
    simpa only [rectSquare, ← Complex.re_sum, ← Matrix.trace_sum, hU] using ht
  have hV1 (x : Q) : ∑ a, rectSquare (V x a) = 1 := by
    simpa only [rectSquare_trace_output, ← Complex.re_sum, ← Matrix.trace_sum, hV] using ht
  have hd (x : Q) : D x = ∑ a, (U x a * (U x a)ᴴ - V x a * (V x a)ᴴ) := by
    simp only [sum_sub_distrib, hV, D, checkChannel]
    congr 1
    apply sum_congr rfl
    intro a _
    simp only [U, Matrix.conjTranspose_mul, (hK x a).eq, hX.eq, Matrix.mul_assoc]
  have hex (x : Q) : (checkEnvelope (K x) (X * X) - X * X).trace.re =
      (∑ a, ((U x a - V x a)ᴴ * (P x * U x a)).trace.re) +
        ∑ a, ((P x * V x a)ᴴ * (U x a - V x a)).trace.re := by
    rw [checkEnvelope, add_sub_cancel_left]
    change (D x)⁺.trace.re = _
    rw [← hPD, hd, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => trace_covariance_change _ _ _ (hP x).isHermitian
  have hcap (Y : Q → A → Matrix N N ℂ) (hY : ∀ x, ∑ a, rectSquare (Y x a) = 1) :
      (∑ x, p x * ∑ a, rectSquare (P x * Y x a)) ≤ 1 := by
    calc
      _ ≤ ∑ x, p x * ∑ a, rectSquare (Y x a) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun a _ => rectSquare_projection_le (hP x) (hPc x) (hPP x) _) (hp x)
      _ = 1 := by simp only [hY, mul_one, hp1]
  rw [show (∑ x, p x * (checkEnvelope (K x) (X * X) - X * X).trace.re) =
      (∑ x, p x * ∑ a, ((U x a - V x a)ᴴ * (P x * U x a)).trace.re) +
        ∑ x, p x * ∑ a, ((P x * V x a)ᴴ * (U x a - V x a)).trace.re by
      simp only [hex, mul_add, sum_add_distrib]]
  have hc₁ := weighted_trace_cauchy p hp (fun x a => U x a - V x a) (fun x a => P x * U x a)
  have hc₂ := weighted_trace_cauchy p hp (fun x a => P x * V x a) (fun x a => U x a - V x a)
  have hu := (Real.sqrt_le_sqrt (hcap U hU1)).trans_eq Real.sqrt_one
  have hv := (Real.sqrt_le_sqrt (hcap V hV1)).trans_eq Real.sqrt_one
  refine (add_le_add (hc₁.trans (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)))
    (hc₂.trans (mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _)))).trans_eq ?_
  simp only [U, V, mul_one, one_mul, two_mul]


omit [Fintype A] [Fintype Q] in
theorem rectSquare_left_contraction (B Y : Matrix N N ℂ)
    (hB : (1 - Bᴴ * B).PosSemidef) :
    rectSquare (B * Y) ≤ rectSquare Y := by
  have h := (Complex.nonneg_iff.mp (hB.conjTranspose_mul_mul_same Y).trace_nonneg).1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at h
  simp only [rectSquare, Matrix.conjTranspose_mul, Matrix.mul_assoc] at h ⊢
  exact sub_nonneg.mp h

omit [Fintype A] [Fintype Q] in
theorem rectSquare_right_contraction (B Y : Matrix N N ℂ)
    (hB : (1 - Bᴴ * B).PosSemidef) :
    rectSquare (Y * Bᴴ) ≤ rectSquare Y := by
  simpa only [← rectSquare_adjoint (Y * Bᴴ), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, rectSquare_adjoint]
    using rectSquare_left_contraction B Yᴴ hB

set_option maxHeartbeats 600000 in
-- Elaborating two nested weighted Gram estimates needs a larger local budget.
/-- Compare the state-adjusted and original checks on a list with both
square-state marginal caps. Matching answers do not multiply the bound. -/
theorem weighted_double_sandwich_change {I : Type*} [Fintype I]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (K L : Q → A → Matrix N N ℂ)
    (hK : ∀ x a, (1 - (K x a)ᴴ * K x a).PosSemidef)
    (hL : ∀ x a, (1 - (L x a)ᴴ * L x a).PosSemidef)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hWl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hWr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    √(∑ x, p x * ∑ a, ∑ i,
        rectSquare (L x a * W i * (L x a)ᴴ - K x a * W i * (K x a)ᴴ)) ≤
      2 * √(∑ x, p x * ∑ a, rectSquare ((L x a - K x a) * X)) := by
  let F (x : Q) (j : A × I) := (L x j.1 - K x j.1) * W j.2 * (L x j.1)ᴴ
  let G (x : Q) (j : A × I) := K x j.1 * W j.2 * (L x j.1 - K x j.1)ᴴ
  have he (x : Q) (j : A × I) : F x j + G x j =
      L x j.1 * W j.2 * (L x j.1)ᴴ - K x j.1 * W j.2 * (K x j.1)ᴴ := by
    simp only [F, G, Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hF (x : Q) (a : A) : (∑ i, rectSquare (F x (a, i))) ≤
      rectSquare ((L x a - K x a) * X) :=
    calc
      _ ≤ ∑ i, rectSquare ((L x a - K x a) * W i) := by
        apply sum_le_sum
        intro i _
        change rectSquare ((L x a - K x a) * W i * (L x a)ᴴ) ≤ _
        exact rectSquare_right_contraction (L x a) ((L x a - K x a) * W i) (hL x a)
      _ ≤ _ := state_gram_collapse (L x a - K x a) W hX hWl
  have hG (x : Q) (a : A) : (∑ i, rectSquare (G x (a, i))) ≤
      rectSquare ((L x a - K x a) * X) := by
    have hi (i : I) : rectSquare (G x (a, i)) ≤
        rectSquare ((L x a - K x a) * (W i)ᴴ) := by
      rw [← rectSquare_adjoint (G x (a, i))]
      simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [← Matrix.mul_assoc]
      exact rectSquare_right_contraction (K x a) _ (hK x a)
    calc
      _ ≤ ∑ i, rectSquare ((L x a - K x a) * (W i)ᴴ) :=
        sum_le_sum fun i _ => hi i
      _ ≤ _ := state_gram_collapse (L x a - K x a) (fun i => (W i)ᴴ) hX
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hWr)
  have h := rectSquare_weighted_triangle p hp F G
  simp only [he, Fintype.sum_prod_type] at h
  rw [two_mul]
  exact h.trans (add_le_add
    (Real.sqrt_le_sqrt (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun a _ => hF x a) (hp x)))
    (Real.sqrt_le_sqrt (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun a _ => hG x a) (hp x))))


/-- The trace cost of the common envelope, combined with M4, yields the
paper's bound on the aggregate change of square-root factors. -/
theorem stateCheck_small_change
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x a, (M x a).PosSemidef)
    (hM1 : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hδ : blockDefect p M X ≤ (1 / 100000 : ℝ) ^ 8) :
    √(∑ x, p x * ∑ a, rectSquare
        ((stateCheckFactor (fun a => CFC.sqrt (M x a)) X a - CFC.sqrt (M x a)) * X)) ≤
      2 * (1 / 100000 : ℝ) ^ 2 := by
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by
    simpa only [K, CFC.sqrt_mul_sqrt_self _ (hM x _).nonneg] using hM1 x
  have hc := block_sqrt_commutator_budget p hp1 hp M hM hM1 hX.isHermitian
  let c := ∑ x, p x * ∑ a, rectSquare (K x a * X - X * K x a)
  have hc' : c ≤ 2 * (1 / 100000 : ℝ) ^ 8 :=
    (show c ≤ 2 * blockDefect p M X from hc).trans (by linarith)
  have hcr : √c ≤ (3 / 2 : ℝ) * (1 / 100000 : ℝ) ^ 4 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
    exact hc'.trans (by norm_num)
  have henv := checkEnvelope_weighted_cost p hp hp1 K hK hK1 hX.isHermitian ht
  have henv' : √(∑ x, p x * (checkEnvelope (K x) (X * X) - X * X).trace.re) ≤
      (7 / 4 : ℝ) * (1 / 100000 : ℝ) ^ 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · change _ ≤ 2 * √c at henv
      calc
        _ ≤ 2 * √c := henv
        _ ≤ 2 * ((3 / 2 : ℝ) * (1 / 100000 : ℝ) ^ 4) := by linarith
        _ ≤ _ := by norm_num
  exact (stateCheck_factor_change p hp K hK hX).trans
    ((add_le_add henv' hcr).trans (by norm_num))

end Papers.LowTotalDegree.RevisedTensor
