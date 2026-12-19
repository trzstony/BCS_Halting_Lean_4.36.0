module

public import Papers.LowTotalDegree.BCSHalting.SharpCheckStep
public import Papers.LowTotalDegree.BCSHalting.CheckRecurrence
public import Papers.LowTotalDegree.RevisedTensor.CheckedListPower
import Mathlib.Tactic

/-! The genuine 160 successive adjusted checks of main.tex §3, with a
summed defect bound for later comparison against the unadjusted isometry. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N Q A I : Type*} [Fintype N] [DecidableEq N] [Fintype Q]
  [Fintype A] [Fintype I]

set_option maxHeartbeats 650000 in
-- Elaborate two recurrences across the recursive finite path type.
open scoped Classical in
theorem checkedListPower_one_sixty {S G : Type*} [Fintype S] [Fintype G]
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
    (hδ : blockDefect law.point M X ≤ (1 / 4096 : ℝ) ^ 8)
    (hd : (∑ i, blockDefect law.point M (W i)) ≤ 3 * (1 / 4096 : ℝ) ^ 2)
    (mref : ℝ) (hm : mref - (1 / 4096 : ℝ) ^ 2 ≤ ∑ i, rectSquare (W i)) :
    let K (x : Q) (a : A) := CFC.sqrt (M x a)
    let U := checkedListPower law.point (fun x => stateCheckFactor (K x) X) W 160
    (∑ i, blockDefect law.point M (U i)) < (1 / 4096 : ℝ) ^ 2 ∧
      (∑ k ∈ range 160, ∑ i, blockDefect law.point M
        (checkedListPower law.point (fun x => stateCheckFactor (K x) X) W k i)) ≤
        13 * (1 / 4096 : ℝ) ^ 2 ∧
      mref - 26 * (1 / 4096 : ℝ) ^ 2 ≤ ∑ i, rectSquare (U i) := by
  classical
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let U := checkedListPower law.point (fun x => stateCheckFactor (K x) X) W
  let d (k : ℕ) := ∑ i, blockDefect law.point M (U k i)
  let m (k : ℕ) := ∑ i, rectSquare (U k i)
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by simpa only [hsq] using (hM x).2
  have hstep (k : ℕ) :
      d (k + 1) ≤ 3 / 4 * d k + 75 * (1 / 4096 : ℝ) ^ 4 ∧
      m k - 2 * d k - 40 * (1 / 4096 : ℝ) ^ 4 ≤ m (k + 1) := by
    have h := checkedListPower_marginals law.point law.point_nonneg law.point_total
      K hK hK1 hX W hl hr k
    have hc := block_dilation_contraction law f B hB hcoll M hM havg (U k)
      hX.isHermitian h.1 h.2 (η := (1 / 4096 : ℝ) ^ 4) (by positivity) (by rwa [← pow_mul])
    have hn := sharp_check_step law.point law.point_nonneg law.point_total
      M hM (U k) hX ht h.1 h.2 hδ hc
    constructor
    · change (∑ j, blockDefect law.point M (weightedCheckedList law.point
          (fun x => stateCheckFactor (K x) X) (U k) j)) ≤ _
      rw [weightedCheckedList_defect law.point law.point_nonneg]
      exact hn.1
    · change _ ≤ ∑ j, rectSquare (weightedCheckedList law.point
          (fun x => stateCheckFactor (K x) X) (U k) j)
      rw [weightedCheckedList_mass law.point law.point_nonneg]
      simpa only [Fintype.sum_prod_type] using hn.2
  have h0d : d 0 = ∑ i, blockDefect law.point M (W i) :=
    Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
  have h0m : m 0 = ∑ i, rectSquare (W i) :=
    Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
  have hdn (j : ℕ) : 0 ≤ d j := sum_nonneg fun i _ =>
    blockDefect_nonneg law.point law.point_total law.point_nonneg M K hK hsq
      (fun x => (hM x).2) (U j i)
  exact one_sixty_check_budget d m mref (h0d.trans_le hd) hdn (hm.trans_eq h0m.symm)
    (fun k => (hstep k).1) (fun k => (hstep k).2)


end Papers.LowTotalDegree.BCSHalting
