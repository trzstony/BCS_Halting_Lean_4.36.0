module

public import Papers.LowTotalDegree.GridReverseRoles
public import Papers.LowTotalDegree.GridStrategySquare
import Mathlib.Tactic

/-! Exact three-branch JNVWY sampler (Figures 1–2, arXiv:2111.08131v3).
Uniform arrays serve as the independent free coordinates and common fixed
suffix. Unused entries are ignored, so this is the conditional product
law in each subcube. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Comparison MixedRounding
open _root_.Papers.LowTotalDegree.Filter
open scoped BigOperators

variable {F : Type} [Fintype F] [Nonempty F] {m : ℕ}

omit [Fintype F] [Nonempty F] in
/-- Index zero corresponds to the maximal subcube, the whole grid. -/
def jnvwySubcubePoint (j : Fin m) (fixed free : Point m F) : Point m F :=
  fun i => if i.val + j.val < m then free i else fixed i

omit [Fintype F] [Nonempty F] in
theorem jnvwySubcubePoint_zero (hm : 0 < m) (fixed free : Point m F) :
    jnvwySubcubePoint ⟨0,hm⟩ fixed free = free := by
  funext i
  simp [jnvwySubcubePoint, i.isLt]

/-- Compare the uniform subcube draws with the maximal subcube component. -/
theorem expect_split_maximal (hm : 0 < m) (f : Fin m → ℝ) :
    (𝔼 j, f j) =
      (f ⟨0,hm⟩ + ∑ j ∈ (univ : Finset (Fin m)).erase ⟨0,hm⟩, f j) / m := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  congr 1
  exact (sum_erase_add univ f (mem_univ (⟨0,hm⟩ : Fin m))).symm.trans (add_comm _ _)

variable {S N H I G : Type} [Fintype S] [DecidableEq S] [Fintype N] [DecidableEq N]
  [Fintype H] [DecidableEq H] [Fintype I] [Fintype G]

/-- Expectation over a shared suffix, then independent uniform points in
it. Each call to the integrand gets only the pair, not the suffix. -/
noncomputable def jnvwySubcubeMean (j : Fin m) (f : OrderedPoints m F → ℝ) : ℝ :=
  𝔼 z : Point m F, 𝔼 x : Point m F, 𝔼 y : Point m F,
    f (jnvwySubcubePoint j z x, jnvwySubcubePoint j z y)

/-- The additional reversal bit is used only by the commutation test. -/
noncomputable def jnvwyPairMean (j : Fin m) (f : HiddenPair (Point m F) → ℝ) : ℝ :=
  𝔼 b : Bool, jnvwySubcubeMean j (fun t => f (b, if b then t.swap else t))

theorem jnvwyPairMean_maximal (hm : 0 < m) (f : HiddenPair (Point m F) → ℝ) :
    jnvwyPairMean (⟨0,hm⟩ : Fin m) f = 𝔼 t, f t := by
  unfold jnvwyPairMean jnvwySubcubeMean
  simp only [jnvwySubcubePoint_zero, Fintype.expect_const]
  refine Eq.trans ?_ (grid_jnvwy_reversal_law f)
  exact expect_congr rfl fun b _ =>
    (Fintype.expect_prod_type (fun t : Point m F × Point m F =>
      f (b, if b then t.swap else t))).symm

variable (base : F) (word : Fin m → Point m F → G → F → S)
    (Z : I → Matrix N H ℂ)
    (Aax : Fin m → Point m F → G → Matrix N N ℂ)
    (Bax : Fin m → Point m F → G → Matrix H H ℂ)
    (Apt : Point m F → S → Matrix N N ℂ) (Bpt : Point m F → S → Matrix H H ℂ)
    (Apair : OrderedPoints m F → (S × S) → Matrix N N ℂ)
    (Bpair : OrderedPoints m F → (S × S) → Matrix H H ℂ)

/-- The rejection of the axis branch, in both assignments and equally
weighted; the pair branch, in both assignments; and the three
synchronicity questions. All losses are measured on the original state. -/
noncomputable def jnvwyFullRejection : ℝ :=
  let a := 𝔼 t : AxisSingle m F,
    lossSum Z (axisEvaluationMeasurement base Aax word t) (Bpt t.2)
  let a' := 𝔼 t : AxisSingle m F,
    lossSum Z (Apt t.2) (axisEvaluationMeasurement base Bax word t)
  let p (j : Fin m) := jnvwyPairMean j (fun t =>
    lossSum Z (gridPairEvaluation Apair t) (Bpt (hiddenTested t)))
  let p' (j : Fin m) := jnvwyPairMean j (fun t =>
    lossSum Z (Apt (hiddenTested t)) (gridPairEvaluation Bpair t))
  let sa := 𝔼 t : AxisSingle m F,
    lossSum Z (Aax t.1 (axisKey base t.1 t.2)) (Bax t.1 (axisKey base t.1 t.2))
  let sp := 𝔼 j : Fin m, jnvwySubcubeMean j (fun t => lossSum Z (Apair t) (Bpair t))
  let s := 𝔼 x, lossSum Z (Apt x) (Bpt x)
  (a + a') / 6 + ((𝔼 j, p j) + 𝔼 j, p' j) / 6 + (s + sa + sp) / 9

set_option maxHeartbeats 700000 in
-- Expose the finitely many branch expectations only after defining each branch loss.
open scoped Classical in
theorem jnvwyFullRejection_split (hm : 0 < m)
    (hAax : ∀ i q, IsPOVM (Aax i q)) (hBax : ∀ i q, IsPOVM (Bax i q))
    (hApt : ∀ x, IsPOVM (Apt x)) (hBpt : ∀ x, IsPOVM (Bpt x))
    (hApair : ∀ t, IsPOVM (Apair t)) (hBpair : ∀ t, IsPOVM (Bpair t)) :
    ∃ rest : ℝ, 0 ≤ rest ∧ jnvwyFullRejection base word Z Aax Bax Apt Bpt Apair Bpair =
      (𝔼 t : AxisSingle m F, lossSum Z (axisEvaluationMeasurement base Aax word t) (Bpt t.2)) / 6 +
      (𝔼 t : AxisSingle m F, lossSum Z (Apt t.2) (axisEvaluationMeasurement base Bax word t)) / 6 +
      (𝔼 t, lossSum Z (gridPairEvaluation Apair t) (Bpt (hiddenTested t))) / (6 * m) +
      (𝔼 x, lossSum Z (Apt x) (Bpt x)) / 9 + rest := by
  let p (t : HiddenPair (Point m F)) :=
    lossSum Z (gridPairEvaluation Apair t) (Bpt (hiddenTested t))
  let p' (t : HiddenPair (Point m F)) :=
    lossSum Z (Apt (hiddenTested t)) (gridPairEvaluation Bpair t)
  let sa := 𝔼 t : AxisSingle m F,
    lossSum Z (Aax t.1 (axisKey base t.1 t.2)) (Bax t.1 (axisKey base t.1 t.2))
  let sp := 𝔼 j : Fin m, jnvwySubcubeMean j (fun t => lossSum Z (Apair t) (Bpair t))
  let pp := ∑ j ∈ (univ : Finset (Fin m)).erase ⟨0,hm⟩, jnvwyPairMean j p
  let pp' := 𝔼 j : Fin m, jnvwyPairMean j p'
  refine ⟨(pp / m + pp') / 6 + (sa + sp) / 9, ?_, ?_⟩
  · have hp (t : HiddenPair (Point m F)) : 0 ≤ p t := by
      refine lossSum_nonneg Z ?_ (hBpt (hiddenTested t))
      exact Merge.group_isPOVM (fun (b : Bool) (a : S × S) => if b then a.2 else a.1)
        (hApair t.2) t.1
    have hp' (t : HiddenPair (Point m F)) : 0 ≤ p' t := by
      refine lossSum_nonneg Z (hApt (hiddenTested t)) ?_
      exact Merge.group_isPOVM (fun (b : Bool) (a : S × S) => if b then a.2 else a.1)
        (hBpair t.2) t.1
    have hpp : 0 ≤ pp := sum_nonneg fun j _ => expect_nonneg fun b _ =>
      expect_nonneg fun z _ => expect_nonneg fun x _ => expect_nonneg fun y _ => hp _
    have hpp' : 0 ≤ pp' := expect_nonneg fun j _ => expect_nonneg fun b _ =>
      expect_nonneg fun z _ => expect_nonneg fun x _ => expect_nonneg fun y _ => hp' _
    have hsa : 0 ≤ sa := expect_nonneg fun t _ => lossSum_nonneg Z
      (hAax t.1 (axisKey base t.1 t.2)) (hBax t.1 (axisKey base t.1 t.2))
    have hsp : 0 ≤ sp := expect_nonneg fun j _ => expect_nonneg fun z _ =>
      expect_nonneg fun x _ => expect_nonneg fun y _ => lossSum_nonneg Z (hApair _) (hBpair _)
    positivity
  · let a := 𝔼 t : AxisSingle m F, lossSum Z (axisEvaluationMeasurement base Aax word t) (Bpt t.2)
    let b := 𝔼 t : AxisSingle m F, lossSum Z (Apt t.2) (axisEvaluationMeasurement base Bax word t)
    let s := 𝔼 x, lossSum Z (Apt x) (Bpt x)
    change (a + b) / 6 + ((𝔼 j, jnvwyPairMean j p) + pp') / 6 + (s + sa + sp) / 9 =
      a / 6 + b / 6 + (𝔼 t, p t) / (6 * m) + s / 9 + ((pp / m + pp') / 6 + (sa + sp) / 9)
    rw [expect_split_maximal hm (fun j => jnvwyPairMean j p), jnvwyPairMean_maximal hm p]
    change (a + b) / 6 + (((𝔼 t, p t) + pp) / m + pp') / 6 + (s + sa + sp) / 9 = _
    ring

end Papers.LowTotalDegree.Grid
