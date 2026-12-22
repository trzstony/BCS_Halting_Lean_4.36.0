module

public import Papers.LowTotalDegree.RevisedTensor.CheckedList
import Mathlib.Tactic

/-! Iterate the concrete state-preserving check on its actual path indices. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

universe u v w

/-- The input index and all sampled check labels, in reverse time order. -/
def CheckPath (Q : Type u) (A : Type v) (I : Type w) : ℕ → Type (max u v w)
  | 0 => ULift.{max u v} I
  | n + 1 => Q × (A × CheckPath Q A I n)

instance checkPathFintype {Q : Type u} {A : Type v} {I : Type w}
    [Fintype Q] [Fintype A] [Fintype I] (n : ℕ) : Fintype (CheckPath Q A I n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (ULift I))
  | succ n ih => exact inferInstanceAs (Fintype (Q × (A × CheckPath Q A I n)))

variable {N : Type*} [Fintype N] {Q : Type u} {A : Type v} {I : Type w}

/-- Apply the same list transformation at each round. -/
noncomputable def checkedListPower (p : Q → ℝ) (L : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) : (k : ℕ) → CheckPath Q A I k → Matrix N N ℂ
  | 0 => fun j => W j.down
  | k + 1 => weightedCheckedList p L (checkedListPower p L W k)

/-- A reflection changes the original index without changing the check history. -/
def checkPathReflect (r : I → I) : (k : ℕ) → CheckPath Q A I k → CheckPath Q A I k
  | 0 => fun j => ⟨r j.down⟩
  | k + 1 => fun j => (j.1, j.2.1, checkPathReflect r k j.2.2)

theorem checkedListPower_reflection (p : Q → ℝ) (L : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) (r : I → I) (hr : ∀ j, W (r j) = (W j)ᴴ)
    (k : ℕ) (j : CheckPath Q A I k) :
    checkedListPower p L W k (checkPathReflect r k j) = (checkedListPower p L W k j)ᴴ := by
  induction k with
  | zero => exact hr j.down
  | succ k ih =>
    exact weightedCheckedList_reflection (checkPathReflect r k) p L _
      ih j.1 j.2.1 j.2.2


variable [Fintype Q] [Fintype A] [Fintype I] [DecidableEq N]

/-- Both admissibility inequalities persist along the list paths. -/
theorem checkedListPower_marginals (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hK1 : ∀ x, ∑ a, K x a * K x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (W : I → Matrix N N ℂ) (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) (k : ℕ) :
    let U := checkedListPower p (fun x => stateCheckFactor (K x) X) W k
    (X * X - ∑ j, U j * (U j)ᴴ).PosSemidef ∧
      (X * X - ∑ j, (U j)ᴴ * U j).PosSemidef := by
  induction k with
  | zero =>
    have h1 : (∑ j : CheckPath Q A I 0, W j.down * (W j.down)ᴴ) = ∑ i, W i * (W i)ᴴ :=
      Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
    have h2 : (∑ j : CheckPath Q A I 0, (W j.down)ᴴ * W j.down) = ∑ i, (W i)ᴴ * W i :=
      Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
    exact ⟨by simpa only [checkedListPower, h1] using hl,
      by simpa only [checkedListPower, h2] using hr⟩
  | succ k ih =>
    exact ⟨weighted_stateCheck_left p hp hp1 K hK hK1 hX _ ih.1,
      weighted_stateCheck_right p hp hp1 K hK hK1 hX _ ih.2⟩

theorem checkedListPower_probe [Nonempty A]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (M : Q → A → Matrix N N ℂ)
    (hM : ∀ x a, (M x a).PosSemidef) (hM1 : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (hnp : ∀ (u : N → ℂ), realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ f : Q → A, (∑ x, p x * realForm (M x (f x)) u u) ≤ 3 / 4)
    (W : I → Matrix N N ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hW : ListProbeBound (X * X) W b) (k : ℕ) :
    ListProbeBound (X * X) (checkedListPower p
      (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X) W k) ((3 / 4) ^ k * b) := by
  induction k with
  | zero =>
    intro v w
    have he : (∑ j : CheckPath Q A I 0, Complex.normSq (star v ⬝ᵥ (W j.down *ᵥ w))) =
        ∑ i, Complex.normSq (star v ⬝ᵥ (W i *ᵥ w)) :=
      Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
    simpa only [checkedListPower, he, pow_zero, one_mul] using hW v w
  | succ k ih =>
    have he : (3 / 4 : ℝ) ^ (k + 1) * b = (3 / 4) * ((3 / 4) ^ k * b) := by
      rw [pow_succ', mul_assoc]
    rw [he]
    exact weighted_stateCheck_probe p hp M hM hM1 hX hnp _ (by positivity) ih


set_option maxHeartbeats 650000 in
-- Elaborate two recurrences across the recursive finite path type.
theorem checkedListPower_ninety {S G : Type*} [Fintype S] [Fintype G] [DecidableEq A]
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
    (hd : (∑ i, blockDefect law.point M (W i)) ≤ 3 * (1 / 100000 : ℝ) ^ 2)
    (mref : ℝ) (hm : mref - (1 / 100000 : ℝ) ^ 2 ≤ ∑ i, rectSquare (W i)) :
    let K (x : Q) (a : A) := CFC.sqrt (M x a)
    let U := checkedListPower law.point (fun x => stateCheckFactor (K x) X) W 90
    (∑ i, blockDefect law.point M (U i)) < (1 / 100000 : ℝ) ^ 2 ∧
      mref - 991 * (1 / 100000 : ℝ) ^ 2 ≤ ∑ i, rectSquare (U i) := by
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
      d (k + 1) ≤ 3 / 4 * d k + 75 * (1 / 100000 : ℝ) ^ 4 ∧
      m k - d k - 8 * (1 / 100000 : ℝ) ^ 2 ≤ m (k + 1) := by
    have h := checkedListPower_marginals law.point law.point_nonneg law.point_total
      K hK hK1 hX W hl hr k
    have hn := stateCheck_commonBlock_M6 law f B hB hcoll M hM havg _ hX ht h.1 h.2 hδ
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
  exact ninety_checks_budget d m mref (h0d.trans_le hd) (hm.trans_eq h0m.symm)
    (fun k => (hstep k).1) (fun k => (hstep k).2)

end Papers.LowTotalDegree.RevisedTensor
