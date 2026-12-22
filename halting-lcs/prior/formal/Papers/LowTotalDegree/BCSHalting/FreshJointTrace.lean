module

public import Papers.LowTotalDegree.BCSHalting.FreshOperatorStep
public import Papers.LowTotalDegree.BCSHalting.OperatorJointError
public import Papers.LowTotalDegree.BCSHalting.FreshScalarBounds

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder

variable {N J G A I S Q : Type*} [Fintype N] [Fintype J] [Fintype G] [Fintype A]
  [Fintype I] [Fintype S] [Fintype Q]

omit [Fintype A] in
open scoped Classical in
theorem fresh_joint_trace_eq
    (law : CommonBlockLaw S Q) (val : S → Q → G → A)
    (table : I → Q → A) (B : S → G → Matrix N N ℂ)
    (W : I → Matrix N J ℂ) (p : I → ℝ) (u : I → N → ℂ)
    (h : ∀ i, W i * (W i)ᴴ = (p i : ℂ) • columnOuter (u i) (u i)) :
    freshJointTrace law val table B W =
      ∑ i, p i * ∑ b, ∑ z, ∑ g ∈ univ.filter (fun g => val b z g ≠ table i z),
        realForm (B b g) (u i) (u i) *
          ∑ x, if val b x g ≠ table i x then law.joint b z x else 0 := by
  have ht (b i g) : ((W i)ᴴ * B b g * W i).trace.re =
      p i * realForm (B b g) (u i) (u i) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm (W i)ᴴ, Matrix.mul_assoc, h,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      trace_column_outer, realForm]
  let F (i : I) (b : S) (z x : Q) (g : G) :=
    if val b z g ≠ table i z ∧ val b x g ≠ table i x then
      law.joint b z x * (p i * realForm (B b g) (u i) (u i)) else 0
  calc
    freshJointTrace law val table B W =
        ∑ t : S × Q × Q, ∑ i, ∑ g, F i t.1 t.2.1 t.2.2 g := by
      simp only [Fintype.sum_prod_type, freshJointTrace, ht, F, sum_filter, Finset.mul_sum]
      refine sum_congr rfl fun b _ => sum_congr rfl fun z _ => sum_congr rfl fun x _ =>
        sum_congr rfl fun i _ => sum_congr rfl fun g _ => ?_
      split_ifs <;> simp
    _ = ∑ i, ∑ b, ∑ z, ∑ g, ∑ x, F i b z x g := by
      rw [sum_comm]
      simp only [Fintype.sum_prod_type]
      exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => sum_congr rfl fun z _ => sum_comm
    _ = _ := by
      simp only [sum_filter, Finset.mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun b _ =>
        sum_congr rfl fun z _ => sum_congr rfl fun g _ => ?_
      by_cases hz : val b z g ≠ table i z
      · rw [ite_eq_left hz, Finset.mul_sum]
        unfold F
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : val b x g ≠ table i x
        · simp [hx, hz]; ring
        · simp [hx]
      · simp [F, hz]

variable [DecidableEq N]

set_option maxHeartbeats 1000000 in
-- Multiple matrix traces and finite weighted sums share the same subtype of columns.
open scoped Classical in
theorem optimal_fresh_operator_step
    (law : CommonBlockLaw S Q) (val : S → Q → G → A)
    (hcoll : ∀ b z g k, val b z g ≠ val b z k →
      (∑ x, if val b x g = val b x k then law.joint b z x else 0) ≤
        (∑ x, law.joint b z x) / 2)
    (B : S → G → Matrix N N ℂ) (hB : ∀ b, Comparison.IsPOVM (B b))
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ b, (law.marginal b x : ℂ) •
        ∑ g ∈ univ.filter (fun g => val b x g = a), B b g) =
      (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (W : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble (X * X) W)
    (hmin : ∀ T, Ensemble (X * X) T → ensembleCost (abstainingCosts law.point M) W ≤
      ensembleCost (abstainingCosts law.point M) T)
    (Z : (Q → A) → Matrix N N ℂ)
    (hZ : ∀ f, (Z f).PosSemidef) (hZW : ∀ f, Z f * Z f = W (some f)) :
    ∃ (U : NonzeroTableColumn Z → Matrix N Unit ℂ) (W' : Option (Q → A) → Matrix N N ℂ),
      (∀ j, X * U j = fun i _ => matrixColumn (Z j.1.1) j.1.2 i) ∧
      (∑ j, (X * U j) * (X * U j)ᴴ) = X * X - W none ∧
      (1 - ∑ j, U j * (U j)ᴴ).PosSemidef ∧ Ensemble (X * X) W' ∧
      (∀ f, W' (some f) = ∑ z, (law.point z : ℂ) • ∑ j ∈ univ.filter
        (fun j : NonzeroTableColumn Z => j.1.1 = f),
        (X * CFC.sqrt (M z (j.1.1 z)) * U j) * (X * CFC.sqrt (M z (j.1.1 z)) * U j)ᴴ) ∧
      let s := ∑ f, (abstainingCosts law.point M (some f) * W (some f)).trace.re
      let s' := ∑ f, (abstainingCosts law.point M (some f) * W' (some f)).trace.re
      let e := blockDefect law.point M X
      let lost := ∑ z, law.point z * ∑ j, ∑ a,
        if a ≠ j.1.1 z then rectSquare (X * CFC.sqrt (M z a) * U j) else 0
      √s' ≤ √(s - (s / 4 - 5 * √(s * e))) + 2 * √(2 * e) ∧
        √lost ≤ √s + √(2 * e) ∧
      s' ≤ 3 * s / 4 + 11 * √(s * e) + 8 * e := by
  classical
  let D (j : NonzeroTableColumn Z) : Matrix N Unit ℂ :=
    fun i _ => matrixColumn (Z j.1.1) j.1.2 i
  let p (j : NonzeroTableColumn Z) := vectorSquare (matrixColumn (Z j.1.1) j.1.2)
  obtain ⟨u, hu, hmax, hcap, hout, htotal, hdom, hs⟩ :=
    optimal_normalized_table_columns (X * X) law.point M W hW hmin Z hZ hZW
  dsimp only at hu hmax hcap hout htotal hdom hs
  have hgram (j : NonzeroTableColumn Z) :
      D j * (D j)ᴴ = (p j : ℂ) • columnOuter (u j) (u j) := by
    rw [hout j]
    ext i k
    change (∑ j' : Unit, D j i j' * star (D j k j')) = _
    simp [D, columnOuter, Matrix.vecMulVec_apply]
  have hg : (X * X - ∑ j, D j * (D j)ᴴ).PosSemidef := by
    simpa only [hgram, p] using hdom
  have herr := operator_joint_error law val hcoll B hB M hM havg u p
    (fun j => j.1.1) (fun j => (hu j).1.le) (fun j => (hu j).2)
    hX.isHermitian (by simpa only [hX.isHermitian.eq, p] using hdom) hmax hcap
  dsimp only at herr
  change (∑ j, p j * _) = _ at hs
  rw [hs, ← fresh_joint_trace_eq law val (fun j => j.1.1) B D p u hgram] at herr
  obtain ⟨U, W', hU, hUc, hW', hret, h1, h2⟩ :=
    fresh_operator_step law val (fun j : NonzeroTableColumn Z => j.1.1) B hB M hM havg hX D hg
  dsimp only at h1 h2 ⊢
  have hcost : (∑ j : NonzeroTableColumn Z,
      (abstainingCosts law.point M (some j.1.1) * (D j * (D j)ᴴ)).trace.re) =
      ∑ f, (abstainingCosts law.point M (some f) * W (some f)).trace.re := by
    rw [← hs]
    refine sum_congr rfl fun j _ => ?_
    rw [hgram, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      trace_column_outer]
    congr 1
    change realForm (abstainingCosts law.point M (some j.1.1)) (u j) (u j) = _
    rw [abstainingCost_table_realForm, realForm_one_eq_vectorSquare, (hu j).2]
  rw [hcost] at h1 h2
  refine ⟨U, W', hU, ?_, hUc, hW', ?_, ?_⟩
  · simp only [hU, hgram, p]
    exact htotal
  · exact hret
  · refine ⟨h1.trans (add_le_add (Real.sqrt_le_sqrt (sub_le_sub_left herr _)) le_rfl), h2, ?_⟩
    have hn (T : Option (Q → A) → Matrix N N ℂ) (hT : Ensemble (X * X) T) :
        0 ≤ ∑ f, (abstainingCosts law.point M (some f) * T (some f)).trace.re :=
      sum_nonneg fun f _ => Comparison.re_trace_mul_nonneg
        (abstaining_table_is_effect law.point law.point_nonneg law.point_total M hM f).1 (hT.1 _)
    have he := blockDefect_nonneg law.point law.point_total law.point_nonneg M
      (fun x a => CFC.sqrt (M x a)) (fun x a => (CFC.sqrt_nonneg _).posSemidef.isHermitian)
      (fun x a => CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg) (fun x => (hM x).2) X
    have hj : 0 ≤ freshJointTrace law val (fun j => j.1.1) B D := by
      unfold freshJointTrace
      exact sum_nonneg fun b _ => sum_nonneg fun z _ => sum_nonneg fun x _ =>
        mul_nonneg (law.joint_nonneg ..) (sum_nonneg fun j _ => sum_nonneg fun g _ =>
          (Complex.nonneg_iff.mp (((hB b).1 g).conjTranspose_mul_mul_same (D j)).trace_nonneg).1)
    exact fresh_cost_square (hn W hW) (hn W' hW') he hj herr h1

end Papers.LowTotalDegree.BCSHalting
