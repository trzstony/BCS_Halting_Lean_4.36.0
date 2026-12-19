module

public import Papers.LowTotalDegree.RevisedTensor.LeftHistory
import Mathlib.Tactic

/-! Compare the actual iterated checks with a one-sided isometry (M14). -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {Q A N I : Type*} [Fintype N] [Fintype Q] [Fintype A] [Fintype I] [DecidableEq N]

set_option maxHeartbeats 650000 in
-- The recursive finite path lists are used in the defect invariant.
theorem checkedListPower_prefix_defect {S G : Type*} [Fintype S] [Fintype G] [DecidableEq A]
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect law.point M X ≤ (1 / 100000 : ℝ) ^ 8)
    (hd : (∑ i, blockDefect law.point M (W i)) ≤ 3 * (1 / 100000 : ℝ) ^ 2) (n : ℕ) :
    let K (x : Q) (a : A) := CFC.sqrt (M x a)
    let U := checkedListPower law.point (fun x => stateCheckFactor (K x) X) W n
    (∑ i, blockDefect law.point M (U i)) ≤ 3 * (1 / 100000 : ℝ) ^ 2 := by
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let U := checkedListPower law.point (fun x => stateCheckFactor (K x) X) W
  let d (k : ℕ) := ∑ i, blockDefect law.point M (U k i)
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by simpa only [hsq] using (hM x).2
  have hstep (k : ℕ) : d (k + 1) ≤ 3 / 4 * d k + 75 * (1 / 100000 : ℝ) ^ 4 := by
    have h := checkedListPower_marginals law.point law.point_nonneg law.point_total
      K hK hK1 hX W hl hr k
    have hn := stateCheck_commonBlock_M6 law f B hB hcoll M hM havg _ hX ht h.1 h.2 hδ
    change (∑ j, blockDefect law.point M (weightedCheckedList law.point
      (fun x => stateCheckFactor (K x) X) (U k) j)) ≤ _
    rw [weightedCheckedList_defect law.point law.point_nonneg]
    exact hn.1
  change d n ≤ _
  induction n with
  | zero =>
    have h0 : d 0 = ∑ i, blockDefect law.point M (W i) :=
      Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
    exact h0.trans_le hd
  | succ n ih =>
    have h := hstep n
    norm_num at h ih ⊢
    linarith

omit [Fintype Q] [Fintype A] [Fintype I] [DecidableEq N] in
/-- The one-sided history reindexed by the same path type as the actual check. -/
noncomputable def leftCheckedPath (p : Q → ℝ) (K : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) (n : ℕ) (j : CheckPath Q A I n) : Matrix N N ℂ :=
  leftAlong p K n (checkPathHistory n j) (W (checkPathInput n j))

omit [Fintype Q] [Fintype A] [Fintype I] [DecidableEq N] in
theorem leftCheckedPath_succ (p : Q → ℝ) (K : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) (n : ℕ) (j : Q × (A × CheckPath Q A I n)) :
    leftCheckedPath p K W (n + 1) j =
      (√(p j.1) : ℂ) • (K j.1 j.2.1 * leftCheckedPath p K W n j.2.2) := rfl

omit [Fintype Q] [Fintype A] [Fintype I] [DecidableEq N] in
theorem leftCheckedPath_at (p : Q → ℝ) (K : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) (n : ℕ) (h : CheckPath Q A Unit n) (i : I) :
    leftCheckedPath p K W n (checkPathAt n h i) = leftAlong p K n h (W i) := by
  rw [leftCheckedPath, checkPathAt_history, checkPathAt_input]

theorem left_step_list_isometry (p : Q → ℝ) (hp1 : ∑ x, p x = 1)
    (K : Q → A → Matrix N N ℂ) (hK : ∀ x, ∑ a, (K x a)ᴴ * K x a = 1)
    (V : I → Matrix N N ℂ) :
    (∑ x, p x * ∑ a, ∑ i, rectSquare (K x a * V i)) = ∑ i, rectSquare (V i) := by
  have he (x : Q) :
      (∑ a, ∑ i, rectSquare (K x a * V i)) = ∑ i, ∑ a, rectSquare (K x a * V i) :=
    Finset.sum_comm
  simp only [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.mul_sum, left_step_isometry p hp1 K hK]

set_option maxHeartbeats 600000 in
-- Two recursive check path expressions are normalized in each telescoping step.
theorem checkAlong_telescope (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (L K : Q → A → Matrix N N ℂ) (hK : ∀ x, ∑ a, (K x a)ᴴ * K x a = 1)
    (W : I → Matrix N N ℂ) (c : ℝ)
    (hlocal : ∀ k,
      let V := checkedListPower p L W k
      √(∑ x, p x * ∑ a, ∑ i, rectSquare (L x a * V i * (L x a)ᴴ - K x a * V i)) ≤ c)
    (n : ℕ) :
    √(∑ j : CheckPath Q A I n,
      rectSquare (checkedListPower p L W n j - leftCheckedPath p K W n j)) ≤ n * c := by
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
      rectSquare (F x (a, i))) ≤ n * c from hh ▸ ih))
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    exact h

set_option maxHeartbeats 650000 in
-- Instantiate the one-step bound at all actual prefixes and reindex the final list.
theorem checkedListPower_oneSided {S G : Type*} [Fintype S] [Fintype G] [DecidableEq A]
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect law.point M X ≤ (1 / 100000 : ℝ) ^ 8)
    (hd : (∑ i, blockDefect law.point M (W i)) ≤ 3 * (1 / 100000 : ℝ) ^ 2) (n : ℕ) :
    let K (x : Q) (a : A) := CFC.sqrt (M x a)
    let L (x : Q) := stateCheckFactor (K x) X
    √(∑ j : CheckPath Q A Unit n × I,
      rectSquare (checkAlong law.point L n j.1 (W j.2) -
        leftAlong law.point K n j.1 (W j.2))) ≤
      n * (2 * (1 / 100000 : ℝ) + 4 * (1 / 100000 : ℝ) ^ 2) := by
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by simpa only [hsq] using (hM x).2
  have hK2 (x : Q) : ∑ a, (K x a)ᴴ * K x a = 1 := by
    simpa only [(hK x _).eq] using hK1 x
  let c : ℝ := 2 * (1 / 100000) + 4 * (1 / 100000) ^ 2
  have hloc (k : ℕ) :
      let V := checkedListPower law.point L W k
      √(∑ x, law.point x * ∑ a, ∑ i,
        rectSquare (L x a * V i * (L x a)ᴴ - K x a * V i)) ≤ c := by
    let V := checkedListPower law.point L W k
    have h := checkedListPower_marginals law.point law.point_nonneg law.point_total
      K hK hK1 hX W hl hr k
    have he := stateCheck_oneSided law.point law.point_nonneg law.point_total M hM V
      hX ht h.1 h.2 hδ
    have hd' := checkedListPower_prefix_defect law f B hB hcoll M hM havg W hX ht hl hr hδ hd k
    have hsqrt := Real.sqrt_le_sqrt hd'
    have hn : √(3 * (1 / 100000 : ℝ) ^ 2) ≤ 2 * (1 / 100000 : ℝ) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * (1 / 100000) by norm_num)]
      apply Real.sqrt_le_sqrt
      norm_num
    exact he.trans (add_le_add (hsqrt.trans hn) le_rfl)
  have h := checkAlong_telescope law.point law.point_nonneg law.point_total L K hK2 W c hloc n
  have hrw : (∑ j : CheckPath Q A I n,
      rectSquare (checkedListPower law.point L W n j - leftCheckedPath law.point K W n j)) =
    ∑ j : CheckPath Q A Unit n × I,
      rectSquare (checkAlong law.point L n j.1 (W j.2) -
        leftAlong law.point K n j.1 (W j.2)) := by
    exact Fintype.sum_equiv (checkPathEquiv n) _ _ fun j => by
      rw [checkedListPower_history]
      rfl
  rwa [hrw] at h

end Papers.LowTotalDegree.RevisedTensor
