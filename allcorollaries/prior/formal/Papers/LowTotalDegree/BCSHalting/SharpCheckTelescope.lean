module

public import Papers.LowTotalDegree.BCSHalting.SharpCheckIteration
public import Papers.LowTotalDegree.RevisedTensor.CheckTelescope
import Mathlib.Tactic

/-! Variable local-error telescope, so the sum of defects in main.tex §3
can be used rather than a bound on the largest individual defect. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting
open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N Q A I : Type*} [Fintype N] [Fintype Q] [Fintype A] [Fintype I]

/-- Last comparison of M6, between the checked matrices and the one-sided list. -/
theorem stateCheck_oneSided_4096 [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8) :
    let K (x : Q) (a : A) := CFC.sqrt (M x a)
    let L (x : Q) := stateCheckFactor (K x) X
    √(∑ x, p x * ∑ a, ∑ i, rectSquare (L x a * W i * (L x a)ᴴ - K x a * W i)) ≤
      √(∑ i, blockDefect p M (W i)) + 4 * (1 / 4096 : ℝ) ^ 2 := by
  classical
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let U (x : Q) (j : A × I) := L x j.1 * W j.2 * (L x j.1)ᴴ
  let V (x : Q) (j : A × I) := K x j.1 * W j.2 * K x j.1
  let Z (x : Q) (j : A × I) := K x j.1 * W j.2
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hKc (x : Q) (a : A) : (1 - (K x a)ᴴ * K x a).PosSemidef := by
    rw [(hK x a).eq, hsq, ← (hM x).2, ← sum_erase_add _ _ (mem_univ a), add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ fun b _ => (hM x).1 b
  have hLc (x : Q) (a : A) : (1 - (L x a)ᴴ * L x a).PosSemidef :=
    stateCheckFactor_contraction (K x) (hK x) hX a
  have hc := weighted_double_sandwich_change p hp K L hKc hLc W hX.isHermitian hl hr
  have hsmall := stateCheck_small_change_4096 p hp hp1 M (fun x => (hM x).1)
    (fun x => (hM x).2) hX ht hδ
  have herror : √(∑ x, p x * ∑ j, rectSquare (U x j - V x j)) ≤
      4 * (1 / 4096 : ℝ) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
    simpa only [Fintype.sum_prod_type, U, V, (hK _ _).eq] using
      hc.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num))
  have he₁ (x : Q) (j : A × I) : (V x j - Z x j) + (U x j - V x j) = U x j - Z x j := by abel
  have hh := rectSquare_weighted_triangle p hp (fun x j => V x j - Z x j)
    (fun x j => U x j - V x j)
  simp only [he₁] at hh
  have hv : √(∑ x, p x * ∑ j, rectSquare (V x j - Z x j)) ≤
      √(∑ i, blockDefect p M (W i)) := by
    simpa only [Fintype.sum_prod_type, V, Z] using
      Real.sqrt_le_sqrt (oneSidedCheck_cost p hp hp1 M hM W)
  simpa only [Fintype.sum_prod_type, U, Z] using hh.trans (add_le_add hv herror)


variable [DecidableEq N]

set_option maxHeartbeats 600000 in
-- Two recursive check path expressions are normalized in each telescoping step.
theorem variable_cost_telescope (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (L K : Q → A → Matrix N N ℂ) (hK : ∀ x, ∑ a, (K x a)ᴴ * K x a = 1)
    (W : I → Matrix N N ℂ) (c : ℕ → ℝ)
    (hlocal : ∀ k,
      let V := checkedListPower p L W k
      √(∑ x, p x * ∑ a, ∑ i, rectSquare (L x a * V i * (L x a)ᴴ - K x a * V i)) ≤ c k)
    (n : ℕ) :
    √(∑ j : CheckPath Q A I n,
      rectSquare (checkedListPower p L W n j - leftCheckedPath p K W n j)) ≤
        ∑ k ∈ range n, c k := by
  induction n with
  | zero =>
    change √(∑ j : CheckPath Q A I 0, rectSquare (W j.down - W j.down)) ≤ _
    simp [rectSquare]
  | succ n ih =>
    let V := checkedListPower p L W n
    let U := leftCheckedPath p K W n
    let E (x : Q) (j : A × CheckPath Q A I n) :=
      L x j.1 * V j.2 * (L x j.1)ᴴ - K x j.1 * V j.2
    let F (x : Q) (j : A × CheckPath Q A I n) := K x j.1 * (V j.2 - U j.2)
    have he (x : Q) (j : A × CheckPath Q A I n) :
        E x j + F x j = L x j.1 * V j.2 * (L x j.1)ᴴ - K x j.1 * U j.2 := by
      simp only [E, F, Matrix.mul_sub]
      abel
    have htri := rectSquare_weighted_triangle p hp E F
    simp only [he, Fintype.sum_prod_type] at htri
    change √(∑ j : Q × (A × CheckPath Q A I n), rectSquare
      (weightedCheckedList p L V j - leftCheckedPath p K W (n + 1) j)) ≤ _
    simp only [leftCheckedPath_succ, weightedCheckedList, ← smul_sub, check_smul_mass _ (hp _),
      Fintype.sum_prod_type, ← Finset.mul_sum]
    have hh : (∑ x, p x * ∑ a, ∑ i, rectSquare (F x (a, i))) =
        ∑ i, rectSquare (V i - U i) := left_step_list_isometry p hp1 K hK fun i => V i - U i
    have hl := hlocal n
    have h := htri.trans (add_le_add hl (show √(∑ x, p x * ∑ a, ∑ i,
      rectSquare (F x (a, i))) ≤ ∑ k ∈ range n, c k from hh ▸ ih))
    rw [Finset.sum_range_succ, add_comm]
    exact h


omit [DecidableEq N] in
theorem telescope_reindex (p : Q → ℝ) (L K : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) (n : ℕ) :
    (∑ j : CheckPath Q A I n,
      rectSquare (checkedListPower p L W n j - leftCheckedPath p K W n j)) =
    ∑ j : CheckPath Q A Unit n × I,
      rectSquare (checkAlong p L n j.1 (W j.2) - leftAlong p K n j.1 (W j.2)) := by
  exact Fintype.sum_equiv (checkPathEquiv n) _ _ fun j => by
    rw [checkedListPower_history]
    rfl

set_option maxHeartbeats 1500000 in
-- The theorem sums the local errors along arbitrary checked paths.
open scoped Classical in
theorem sharp_checkedListPower_oneSided
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8)
    (n : ℕ)
    (hsum : (∑ j ∈ range n, ∑ i, blockDefect p M
      (checkedListPower p (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X)
        W j i)) ≤ 13 * (1 / 4096 : ℝ) ^ 2) :
    let K (x : Q) (a : A) := CFC.sqrt (M x a)
    let L (x : Q) := stateCheckFactor (K x) X
    √(∑ j : CheckPath Q A Unit n × I,
      rectSquare (checkAlong p L n j.1 (W j.2) -
        leftAlong p K n j.1 (W j.2))) ≤
      Real.sqrt (13 * n : ℝ) * (1 / 4096) + 4 * n * (1 / 4096 : ℝ) ^ 2 := by
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by simpa only [hsq] using (hM x).2
  have hK2 (x : Q) : ∑ a, (K x a)ᴴ * K x a = 1 := by
    simpa only [(hK x _).eq] using hK1 x
  let D (k : ℕ) := ∑ i, blockDefect p M
    (checkedListPower p L W k i)
  let c (k : ℕ) : ℝ := Real.sqrt (D k) + 4 * (1 / 4096 : ℝ) ^ 2
  have hloc (k : ℕ) :
      let V := checkedListPower p L W k
      √(∑ x, p x * ∑ a, ∑ i,
        rectSquare (L x a * V i * (L x a)ᴴ - K x a * V i)) ≤ c k := by
    let V := checkedListPower p L W k
    have h := checkedListPower_marginals p hp hp1
      K hK hK1 hX W hl hr k
    exact stateCheck_oneSided_4096 p hp hp1 M hM V
      hX ht h.1 h.2 hδ
  have h := variable_cost_telescope p hp hp1 L K hK2 W c hloc n
  have hn (j : ℕ) : 0 ≤ D j := sum_nonneg fun i _ =>
    blockDefect_nonneg p hp1 hp M K hK hsq
      (fun x => (hM x).2) _
  change (∑ j ∈ range n, D j) ≤ 13 * (1 / 4096 : ℝ) ^ 2 at hsum
  have hc' : (∑ j ∈ range n, c j) ≤
      Real.sqrt (13 * n : ℝ) * (1 / 4096) + 4 * n * (1 / 4096 : ℝ) ^ 2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (range n) (fun j => Real.sqrt (D j))
      (fun _ => (1 : ℝ))
    simp only [mul_one, Real.sq_sqrt (hn _), one_pow, sum_const, card_range, nsmul_eq_mul,
      mul_one] at hh
    have hi : (∑ j ∈ range n, Real.sqrt (D j)) ≤
        Real.sqrt (13 * n : ℝ) * (1 / 4096) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4096),
        ← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (hh.trans (by
        have hq := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ n)
        convert hq using 1 ; ring))
    have he : (∑ j ∈ range n, (4 * (1 / 4096 : ℝ) ^ 2)) =
        4 * n * (1 / 4096 : ℝ) ^ 2 := by
      norm_num [sum_const, nsmul_eq_mul] ; ring
    simpa only [c, sum_add_distrib, he] using
      add_le_add hi (le_refl (4 * n * (1 / 4096 : ℝ) ^ 2))
  have h := h.trans hc'
  exact (congrArg Real.sqrt (telescope_reindex p L K W n).symm).trans_le h


end Papers.LowTotalDegree.BCSHalting
