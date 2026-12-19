module

public import Papers.LowTotalDegree.BCSHalting.NormalizedEnsemble
public import Papers.LowTotalDegree.BCSHalting.JointMoments
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N S Q G A I : Type*} [Fintype N] [Fintype S] [Fintype Q]
  [Fintype G] [Fintype A] [Fintype I] [DecidableEq N]

omit [Fintype S] [Fintype Q] [Fintype G] [Fintype A] [Fintype I] [DecidableEq N] in
theorem realForm_finset (s : Finset G) (E : G → Matrix N N ℂ) (u : N → ℂ) :
    realForm (∑ g ∈ s, E g) u u = ∑ g ∈ s, realForm (E g) u u := by
  simp only [realForm, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

omit [Fintype S] [Fintype Q] [Fintype G] [Fintype I] in
theorem unit_povm_distribution (E : A → Matrix N N ℂ) (hE : Comparison.IsPOVM E)
    (u : N → ℂ) (hu : vectorSquare u = 1) :
    (∀ a, 0 ≤ realForm (E a) u u ∧ realForm (E a) u u ≤ 1) ∧
      ∑ a, realForm (E a) u u = 1 := by
  have h₁ : ∑ a, realForm (E a) u u = 1 := by
    rw [realForm_sum, hE.2, realForm_one_eq_vectorSquare, hu]
  refine ⟨fun a => ⟨realForm_psd_nonneg (hE.1 a) u, ?_⟩, h₁⟩
  rw [← h₁]
  classical
  exact single_le_sum (fun b _ => realForm_psd_nonneg (hE.1 b) u) (mem_univ _)

omit [Fintype N] [Fintype S] [Fintype Q] [Fintype A] [Fintype I] in
open scoped Classical in
theorem grouped_word_effect (E : G → Matrix N N ℂ) (hE : Comparison.IsPOVM E)
    (g : G → A) (a : A) :
    (∑ k ∈ univ.filter (fun k => g k = a), E k).PosSemidef ∧
    (1 - ∑ k ∈ univ.filter (fun k => g k = a), E k).PosSemidef := by
  refine ⟨Matrix.posSemidef_sum _ (fun k _ => hE.1 k), ?_⟩
  rw [← hE.2, ← sum_filter_add_sum_filter_not univ (fun k => g k = a) E, add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ (fun k _ => hE.1 k)

omit [Fintype S] [Fintype Q] [Fintype A] [Fintype I] in
open scoped Classical in
theorem grouped_word_error (E : G → Matrix N N ℂ) (hE : Comparison.IsPOVM E)
    (g : G → A) (a : A) (u : N → ℂ) (hu : vectorSquare u = 1) :
    (∑ k ∈ univ.filter (fun k => g k ≠ a), realForm (E k) u u) =
      1 - realForm (∑ k ∈ univ.filter (fun k => g k = a), E k) u u := by
  have hs := (unit_povm_distribution E hE u hu).2
  have hsplit := sum_filter_add_sum_filter_not univ (fun k => g k = a)
    (fun k => realForm (E k) u u)
  rw [← realForm_finset, hs] at hsplit
  linarith only [hsplit]

set_option maxHeartbeats 400000 in
-- The proof rearranges weighted sums over three finite index types.
open scoped Classical in
/-- Equation (e6) with the actual POVMs, for a normalized weighted table
ensemble satisfying the proved optimal-label and one-eighth bounds. -/
theorem operator_joint_error
    (law : CommonBlockLaw S Q) (val : S → Q → G → A)
    (hcoll : ∀ b z g k, val b z g ≠ val b z k →
      (∑ x, if val b x g = val b x k then law.joint b z x else 0) ≤
        (∑ x, law.joint b z x) / 2)
    (B : S → G → Matrix N N ℂ) (hB : ∀ b, Comparison.IsPOVM (B b))
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ b, (law.marginal b x : ℂ) •
        ∑ g ∈ univ.filter (fun g => val b x g = a), B b g) =
      (law.point x : ℂ) • M x a)
    (u : I → N → ℂ) (w : I → ℝ) (table : I → Q → A)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, vectorSquare (u i) = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hdom : (X * Xᴴ - ∑ i, (w i : ℂ) • columnOuter (u i) (u i)).PosSemidef)
    (hmax : ∀ i x, 0 < law.point x → ∀ a,
      realForm (M x a) (u i) (u i) ≤ realForm (M x (table i x)) (u i) (u i))
    (hcap : ∀ i, 1 - (∑ x, law.point x * realForm (M x (table i x)) (u i) (u i)) ≤ 1 / 8) :
    let s := ∑ i, w i * (1 - ∑ x, law.point x * realForm (M x (table i x)) (u i) (u i))
    s / 4 - 5 * √(s * blockDefect law.point M X) ≤
      ∑ i, w i * ∑ b, ∑ z, ∑ g ∈ univ.filter (fun g => val b z g ≠ table i z),
        realForm (B b g) (u i) (u i) *
          ∑ x, if val b x g ≠ table i x then law.joint b z x else 0 := by
  let E (b : S) (x : Q) (a : A) := ∑ g ∈ univ.filter (fun g => val b x g = a), B b g
  let μ (i : I) (b : S) (g : G) := realForm (B b g) (u i) (u i)
  let π (i : I) (x : Q) (a : A) := realForm (M x a) (u i) (u i)
  let f (i : I) (x : Q) := 1 - π i x (table i x)
  let F (i : I) (b : S) (x : Q) :=
    1 - realForm (E b x (table i x)) (u i) (u i)
  have hF (i b x) : F i b x =
      ∑ g ∈ univ.filter (fun g => val b x g ≠ table i x), μ i b g :=
    (grouped_word_error (B b) (hB b) (val b x) (table i x) (u i) (hu i)).symm
  have hπ (i x) := unit_povm_distribution (M x) (hM x) (u i) (hu i)
  have hμ (i b) := unit_povm_distribution (B b) (hB b) (u i) (hu i)
  have hmean (i x) : ∑ b, law.marginal b x * F i b x = law.point x * f i x := by
    have h := congrArg (fun H => realForm H (u i) (u i)) (havg x (table i x))
    change realForm (∑ b, (law.marginal b x : ℂ) • E b x (table i x)) (u i) (u i) = _ at h
    simp only [← realForm_sum, realForm_matrix_smul] at h
    simp only [F, f, π, mul_sub, mul_one, sum_sub_distrib, law.marginal_point, h]
  have ht (i : I) : (∑ x, law.point x * f i x) =
      1 - ∑ x, law.point x * π i x (table i x) := by
    simp only [f, mul_sub, mul_one, sum_sub_distrib, law.point_total]
  have : Nonempty Q := by
    by_contra! h
    let := h
    simpa using law.point_total
  by_cases hi : IsEmpty I
  · let := hi
    simp
  have : Nonempty I := not_isEmpty_iff.mp hi
  have : Nonempty A := ⟨table (Classical.choice inferInstance) (Classical.choice inferInstance)⟩
  choose a ha using fun i : I => fun b : S => fun x : Q =>
    exists_realForm_max_deviation (E b x) (M x) (u i)
  let D (i : I) (b : S) (x : Q) :=
    |realForm (E b x (a i b x) - M x (a i b x)) (u i) (u i)|
  have hD (i b x) : 0 ≤ D i b x := abs_nonneg _
  have hdev (i b x) : |F i b x - f i x| ≤ D i b x := by
    change |(1 - realForm (E b x (table i x)) (u i) (u i)) -
      (1 - π i x (table i x))| ≤ _
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact ha i b x (table i x)
  have hdis (i b z) (hz : 0 < law.marginal b z) (g : G) (hg : val b z g ≠ table i z) :
      1 / 2 - D i b z ≤ ∑ k ∈ univ.filter (fun k => val b z k ≠ val b z g), μ i b k := by
    have hp : 0 < law.point z := by
      rw [← law.marginal_point]
      exact hz.trans_le (single_le_sum (fun k _ => law.marginal_nonneg k z) (mem_univ _))
    refine differs_mass_lower (val b z) (μ i b) (hμ i b).2 (π i z)
      (fun l => ((hπ i z).1 l).1) (hπ i z).2 (table i z) (hmax i z hp) (D i b z) ?_ g hg
    intro c
    rw [← realForm_finset]
    exact (le_abs_self _).trans (ha i b z c)
  have hv := conditional_vector_variance (fun x b => law.marginal b x) law.point
    (fun x b => law.marginal_nonneg b x) law.point_nonneg law.point_total law.marginal_point E M
    (fun b x c => (grouped_word_effect (B b) (hB b) (val b x) c).1)
    (fun b x c => (grouped_word_effect (B b) (hB b) (val b x) c).2)
    hM havg u w hw hu hX hdom (fun x b i => D i b x) (fun x b i => a i b x)
    (fun x b i => by simp only [D, sq_abs, le_refl])
  have hvar : (∑ i, w i * ∑ b, ∑ x, law.marginal b x * (D i b x) ^ 2) ≤
      blockDefect law.point M X := by
    convert hv using 1
    simp only [Finset.mul_sum]
    rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset S)),
      sum_comm (s := (univ : Finset Q)) (t := (univ : Finset S))]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset Q))]
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
    ring
  have hh := common_block_joint_error law val hcoll w hw table μ
    (fun i b g => ((hμ i b).1 g).1) (fun i b => (hμ i b).2) f
    (fun i x => ⟨sub_nonneg.mpr ((hπ i x).1 (table i x)).2,
      sub_le_self _ ((hπ i x).1 (table i x)).1⟩)
    D hD hdis F hF hmean (fun i => (ht i).trans_le (hcap i)) _ hvar hdev
  simpa only [ht, π, μ] using hh

omit [Fintype I] in
open scoped Classical in
theorem optimal_operator_joint_error
    (law : CommonBlockLaw S Q) (val : S → Q → G → A)
    (hcoll : ∀ b z g k, val b z g ≠ val b z k →
      (∑ x, if val b x g = val b x k then law.joint b z x else 0) ≤
        (∑ x, law.joint b z x) / 2)
    (B : S → G → Matrix N N ℂ) (hB : ∀ b, Comparison.IsPOVM (B b))
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ b, (law.marginal b x : ℂ) •
        ∑ g ∈ univ.filter (fun g => val b x g = a), B b g) =
      (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (W : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble (X * X) W)
    (hmin : ∀ V, Ensemble (X * X) V → ensembleCost (abstainingCosts law.point M) W ≤
      ensembleCost (abstainingCosts law.point M) V)
    (Z : (Q → A) → Matrix N N ℂ)
    (hZ : ∀ f, (Z f).PosSemidef) (hZW : ∀ f, Z f * Z f = W (some f)) :
    ∃ u : NonzeroTableColumn Z → N → ℂ,
      (∀ j, vectorSquare (u j) = 1) ∧
      let w := fun j : NonzeroTableColumn Z => vectorSquare (matrixColumn (Z j.1.1) j.1.2)
      let s := ∑ f, (abstainingCosts law.point M (some f) * W (some f)).trace.re
      s / 4 - 5 * √(s * blockDefect law.point M X) ≤
        ∑ j, w j * ∑ b, ∑ z, ∑ g ∈ univ.filter (fun g => val b z g ≠ j.1.1 z),
          realForm (B b g) (u j) (u j) *
            ∑ x, if val b x g ≠ j.1.1 x then law.joint b z x else 0 := by
  obtain ⟨u, hu, hmax, hcap, hout, htotal, hdom, hs⟩ :=
    optimal_normalized_table_columns (X * X) law.point M W hW hmin Z hZ hZW
  refine ⟨u, fun j => (hu j).2, ?_⟩
  have hh := operator_joint_error law val hcoll B hB M hM havg u
    (fun j => vectorSquare (matrixColumn (Z j.1.1) j.1.2)) (fun j => j.1.1)
    (fun j => (hu j).1.le) (fun j => (hu j).2) hX (by rwa [hX.eq]) hmax hcap
  dsimp only at hh ⊢
  rw [hs] at hh
  exact hh

end Papers.LowTotalDegree.BCSHalting
