module

public import Papers.LowTotalDegree.GridCheckedMass
public import Papers.LowTotalDegree.GridIterationConstants
import Mathlib.Tactic

/-! Iterate the exact grid estimates on the true checked list histories.
The only geometric input to this part is the list-wise M3 bound. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder BigOperators

variable {N Q A I : Type} [Fintype N] [Fintype Q] [Fintype A] [Fintype I]

omit [Fintype I] in
/-- The input to the weighted minimax proof is the exact M3 bound for every
list with both square-state marginal caps. -/
def GridM3Budget [DecidableEq N] (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (X : Matrix N N ℂ) : Prop :=
  ∀ {J : Type} [Fintype J] (W : J → Matrix N N ℂ),
    (X * X - ∑ j, W j * (W j)ᴴ).PosSemidef →
    (X * X - ∑ j, (W j)ᴴ * W j).PosSemidef →
    √(checkedListDefect p M (fun x a => CFC.sqrt (M x a)) W) ≤
      √((∑ j, blockDefect p M (W j)) / 2) + 14 * (1 / 4096 : ℝ) ^ 4

theorem grid_weighted_stateCheck_probe [DecidableEq N] [Nonempty A]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (M : Q → A → Matrix N N ℂ)
    (hM : ∀ x a, (M x a).PosSemidef) (hM1 : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (hnp : ∀ (u : N → ℂ), realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ f : Q → A, (∑ x, p x * realForm (M x (f x)) u u) ≤ 7 / 8)
    (W : I → Matrix N N ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hW : ListProbeBound (X * X) W b) :
    ListProbeBound (X * X) (weightedCheckedList p
      (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X) W) (7 / 8 * b) := by
  intro v w
  simpa only [Fintype.sum_prod_type, weightedCheckedList, check_smul_probe _ (hp _),
    mul_sum] using grid_stateCheck_probe_contraction p hp M hM hM1 hX
      (grid_homogeneous_no_prediction p M hnp) W hb hW v w


theorem grid_checkedListPower_probe [DecidableEq N] [Nonempty A]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (M : Q → A → Matrix N N ℂ)
    (hM : ∀ x a, (M x a).PosSemidef) (hM1 : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (hnp : ∀ (u : N → ℂ), realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ f : Q → A, (∑ x, p x * realForm (M x (f x)) u u) ≤ 7 / 8)
    (W : I → Matrix N N ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hW : ListProbeBound (X * X) W b) (k : ℕ) :
    ListProbeBound (X * X) (checkedListPower p
      (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X) W k) ((7 / 8) ^ k * b) := by
  induction k with
  | zero =>
    intro v w
    have he : (∑ j : CheckPath Q A I 0, Complex.normSq (star v ⬝ᵥ (W j.down *ᵥ w))) =
        ∑ i, Complex.normSq (star v ⬝ᵥ (W i *ᵥ w)) :=
      Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
    simpa only [checkedListPower, he, pow_zero, one_mul] using hW v w
  | succ k ih =>
    have he : (7 / 8 : ℝ) ^ (k + 1) * b = (7 / 8) * ((7 / 8) ^ k * b) := by
      rw [pow_succ', mul_assoc]
    rw [he]
    exact grid_weighted_stateCheck_probe p hp M hM hM1 hX hnp _ (by positivity) ih


/-- The true checked lists satisfy the exact M6 recurrences at all depths. -/
theorem grid_checkPower_recurrences [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8)
    (hM3 : GridM3Budget p M X) :
    let U := checkedListPower p (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X) W
    let d := fun k => ∑ i, blockDefect p M (U k i)
    let m := fun k => ∑ i, rectSquare (U k i)
    ∀ k, d (k + 1) ≤ 3 / 4 * d k + 75 * (1 / 4096 : ℝ) ^ 4 ∧
        m k - 2 * d k - 40 * (1 / 4096 : ℝ) ^ 4 ≤ m (k + 1) := by
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let U := checkedListPower p L W
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by
    simp only [K, CFC.sqrt_mul_sqrt_self _ ((hM x).1 _).nonneg, (hM x).2]
  dsimp only
  intro k
  have hh := checkedListPower_marginals p hp hp1 K hK hK1 hX W hl hr k
  have hm3 := hM3 (U k) hh.1 hh.2
  have hd := grid_stateCheck_defect p hp hp1 M (fun x => (hM x).1) (fun x => (hM x).2)
    (U k) hX ht hh.1 hh.2 hδ hm3
  have hm := grid_stateCheck_mass p hp hp1 M (fun x => (hM x).1) (fun x => (hM x).2)
    (U k) hX ht hh.1 hh.2 hδ
  constructor
  · change (∑ j, blockDefect p M (weightedCheckedList p L (U k) j)) ≤ _
    rw [weightedCheckedList_defect p hp]
    exact hd
  · change _ ≤ ∑ j, rectSquare (weightedCheckedList p L (U k) j)
    rw [weightedCheckedList_mass p hp]
    simpa only [Fintype.sum_prod_type] using hm

/-- The 160-step minimax challenger keeps the needed mass and is again below
the admissible defect threshold. The sum over prefixes is retained for the
shorter telescope. -/
theorem grid_checkedPower_160 [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8)
    (hM3 : GridM3Budget p M X)
    (hd : (∑ i, blockDefect p M (W i)) ≤ 3 * (1 / 4096 : ℝ) ^ 2)
    (mref : ℝ) (hm : mref - (1 / 4096 : ℝ) ^ 2 ≤ ∑ i, rectSquare (W i)) :
    let U := checkedListPower p (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X) W
    let d := fun k => ∑ i, blockDefect p M (U k i)
    let m := fun k => ∑ i, rectSquare (U k i)
    d 160 < (1 / 4096 : ℝ) ^ 2 ∧
      mref - 26 * (1 / 4096 : ℝ) ^ 2 ≤ m 160 ∧
      (∑ j ∈ range 160, d j) ≤ 13 * (1 / 4096 : ℝ) ^ 2 := by
  let U := checkedListPower p (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X) W
  let d (k : ℕ) := ∑ i, blockDefect p M (U k i)
  let m (k : ℕ) := ∑ i, rectSquare (U k i)
  have h0d : d 0 = ∑ i, blockDefect p M (W i) :=
    Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
  have h0m : m 0 = ∑ i, rectSquare (W i) :=
    Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
  have hstep := grid_checkPower_recurrences p hp hp1 M hM W hX ht hl hr hδ hM3
  have hD := grid_check_defect_iteration d (h0d.trans_le hd) (fun k => (hstep k).1)
  have hM := grid_check_mass_iteration d m mref (h0d.trans_le hd) (fun k => (hstep k).1)
    (hm.trans_eq h0m.symm) (fun k => (hstep k).2)
  exact ⟨hD.1, hM, hD.2.1⟩

end Papers.LowTotalDegree.Grid
