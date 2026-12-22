module

public import Papers.LowTotalDegree.GridStateCheck
public import Papers.LowTotalDegree.RevisedTensor.CheckTelescope
import Mathlib.Tactic

/-! Exact operator defect recurrence and nonuniform telescoping for the grid
one-vector argument, leaving the strengthened mass estimate separate. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder BigOperators

variable {N Q A I : Type*} [Fintype N] [Fintype Q] [Fintype A] [Fintype I]

/-- Last comparison of M6, at the manuscript's threshold. -/
theorem grid_stateCheck_oneSided [DecidableEq N]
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
  have hsmall := grid_stateCheck_small_change p hp hp1 M (fun x => (hM x).1)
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

set_option maxHeartbeats 600000 in
-- Combine the two estimates for product-indexed matrix arrays.
theorem grid_stateCheck_defect [DecidableEq N] (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x a, (M x a).PosSemidef)
    (hM1 : ∀ x, ∑ a, M x a = 1)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8)
    (hM3 : √(checkedListDefect p M (fun x a => CFC.sqrt (M x a)) W) ≤
      √((∑ i, blockDefect p M (W i)) / 2) + 14 * (1 / 4096 : ℝ) ^ 4) :
    let L (x : Q) := stateCheckFactor (fun a => CFC.sqrt (M x a)) X
    let U (x : Q) (j : A × I) := L x j.1 * W j.2 * (L x j.1)ᴴ
    arrayDefect p M U ≤ 3 / 4 * (∑ i, blockDefect p M (W i)) +
      75 * (1 / 4096 : ℝ) ^ 4 := by
  classical
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let U (x : Q) (j : A × I) := L x j.1 * W j.2 * (L x j.1)ᴴ
  let V (x : Q) (j : A × I) := K x j.1 * W j.2 * (K x j.1)ᴴ
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ (hM x a).nonneg
  have hKc (x : Q) (a : A) : (1 - (K x a)ᴴ * K x a).PosSemidef := by
    rw [(hK x a).eq, hsq, ← hM1 x, ← sum_erase_add _ _ (mem_univ a), add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ fun b _ => hM x b
  have hLc (x : Q) (a : A) : (1 - (L x a)ᴴ * L x a).PosSemidef :=
    stateCheckFactor_contraction (K x) (hK x) hX a
  have hc := weighted_double_sandwich_change p hp K L hKc hLc W hX.isHermitian hl hr
  have hsmall := grid_stateCheck_small_change p hp hp1 M hM hM1 hX ht hδ
  have herror : √(∑ x, p x * ∑ j, rectSquare (U x j - V x j)) ≤
      4 * (1 / 4096 : ℝ) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
    simpa only [Fintype.sum_prod_type, U, V] using
      hc.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num))
  have hvd : arrayDefect p M V = checkedListDefect p M K W := by
    simp only [arrayDefect, checkedListDefect, V, Fintype.sum_prod_type, (hK _ _).eq]
    exact sum_congr rfl fun x _ => congrArg (p x * ·) Finset.sum_comm
  have hnonneg (Y : Matrix N N ℂ) := blockDefect_nonneg p hp1 hp M K hK hsq hM1 Y
  have hu : 0 ≤ arrayDefect p M U :=
    sum_nonneg fun x _ => mul_nonneg (hp x) (sum_nonneg fun j _ => hnonneg (U x j))
  change arrayDefect p M U ≤ _
  refine grid_stateCheck_defect_recurrence (sum_nonneg fun i _ => hnonneg (W i)) hu ?_
  have h := arrayDefect_change p hp hp1 M K hK hsq hM1 U V
  rw [hvd] at h
  exact h.trans (add_le_add hM3 herror)

set_option maxHeartbeats 600000 in
-- Recursive lists reindex the previous histories at each check.
/-- Telescope different prefix costs, retaining their sum rather than
multiplying one worst-case cost by the number of checks. -/
theorem grid_checkAlong_telescope [DecidableEq N] (p : Q → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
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

end Papers.LowTotalDegree.Grid
