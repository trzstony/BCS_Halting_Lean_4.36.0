module

public import Papers.LowTotalDegree.BCSHalting.FreshWeightEstimate
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N S Q A G : Type*} [Fintype N] [Fintype S] [Fintype Q] [Fintype A] [Fintype G]
  [Nonempty A]

set_option maxHeartbeats 600000 in
-- For a single optimum, combine all four finite trace estimates and their exact constants.
open scoped Classical in
theorem sharp_abstaining_ensemble_bound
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
    (hmin : ∀ V, Ensemble (X * X) V → ensembleCost (abstainingCosts law.point M) W ≤
      ensembleCost (abstainingCosts law.point M) V) :
    (∑ f, (abstainingCosts law.point M (some f) * W (some f)).trace.re) + (W none).trace.re ≤
      (2 : ℝ) ^ 121 * blockDefect law.point M X := by
  classical
  let Z (f : Q → A) := CFC.sqrt (W (some f))
  have hZ (f) : (Z f).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hZW (f) : Z f * Z f = W (some f) := CFC.sqrt_mul_sqrt_self _ (hW.1 _).nonneg
  obtain ⟨U, W', _, hGram, hUc, hW', hret, _, hnorm, hcost⟩ :=
    optimal_fresh_operator_step law val hcoll B hB M hM havg hX W hW hmin Z hZ hZW
  let s := ∑ f, (abstainingCosts law.point M (some f) * W (some f)).trace.re
  let s' := ∑ f, (abstainingCosts law.point M (some f) * W' (some f)).trace.re
  let e := blockDefect law.point M X
  let lost := ∑ z, law.point z * ∑ j, ∑ a,
    if a ≠ (j : NonzeroTableColumn Z).1.1 z then
      rectSquare (X * CFC.sqrt (M z a) * U j) else 0
  have hl : 0 ≤ lost := by
    refine sum_nonneg fun z _ => mul_nonneg (law.point_nonneg z) ?_
    refine sum_nonneg fun j _ => sum_nonneg fun a _ => ?_
    split
    · exact (Complex.nonneg_iff.mp
        (Matrix.posSemidef_conjTranspose_mul_self (X * CFC.sqrt (M z a) * U j)).trace_nonneg).1
    · exact le_rfl
  have hs : 0 ≤ s := sum_nonneg fun f _ => Comparison.re_trace_mul_nonneg
    (abstaining_table_is_effect law.point law.point_nonneg law.point_total M hM f).1 (hW.1 _)
  have he : 0 ≤ e := blockDefect_nonneg law.point law.point_total law.point_nonneg M
    (fun x a => CFC.sqrt (M x a)) (fun x a => (CFC.sqrt_nonneg _).posSemidef.isHermitian)
    (fun x a => CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg) (fun x => (hM x).2) X
  have hlor : √lost ≤ √s + √(2 * e) := hnorm
  have hls := fresh_lost_square hs hl he hlor
  have hd := optimal_fresh_weight_change law.point law.point_nonneg law.point_total
    M hM hX U hUc W W' hW hW' hmin hGram (fun j => j.1.1) hret
  change (W' none).trace.re - (W none).trace.re ≤ lost + 116 * √(s * e) at hd
  have hchange : (W' none).trace.re - (W none).trace.re ≤ s + 119 * √(s * e) + 2 * e :=
    by linarith only [hd, hls]
  have hm := hmin W' hW'
  have hc (T : Option (Q → A) → Matrix N N ℂ) :
      ensembleCost (abstainingCosts law.point M) T =
        (T none).trace.re / 8 +
          ∑ f, (abstainingCosts law.point M (some f) * T (some f)).trace.re := by
    rw [ensembleCost, Fintype.sum_option]
    unfold abstainingCosts
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    congr 1
    ring
  rw [hc, hc] at hm
  have hopt : s ≤ s' + ((W' none).trace.re - (W none).trace.re) / 8 := by
    change (W none).trace.re / 8 + s ≤ (W' none).trace.re / 8 + s' at hm
    linarith only [hm]
  have hm' := optimal_abstention_mass law val B hB hcoll M hM havg hX W hW hmin
  dsimp only at hm'
  have hκ : 0 < ((2 : ℝ) ^ 96)⁻¹ := by positivity
  have hκ₁ : ((2 : ℝ) ^ 96)⁻¹ ≤ 1 := by norm_num
  have hmass : (W none).trace.re ≤ (((2 : ℝ) ^ 96)⁻¹)⁻¹ * (√e + 25 * √s) ^ 2 := by
    simpa only [inv_inv] using hm'
  have hh := ensemble_scalar_close he hs hκ hκ₁ hmass hcost hchange hopt
  rw [inv_inv, ← pow_add] at hh
  exact hh

set_option maxHeartbeats 500000 in
-- Remove the abstaining outcome and prove the exact retained-trace inequality.
open scoped Classical in
theorem sharp_simultaneous_prediction
    (law : CommonBlockLaw S Q) (val : S → Q → G → A)
    (hcoll : ∀ b z g k, val b z g ≠ val b z k →
      (∑ x, if val b x g = val b x k then law.joint b z x else 0) ≤
        (∑ x, law.joint b z x) / 2)
    (B : S → G → Matrix N N ℂ) (hB : ∀ b, Comparison.IsPOVM (B b))
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ b, (law.marginal b x : ℂ) •
        ∑ g ∈ univ.filter (fun g => val b x g = a), B b g) =
      (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.PosSemidef) :
    ∃ T : (Q → A) → Matrix N N ℂ, Ensemble (X * X) T ∧
      (∑ f, (abstainingCosts law.point M (some f) * T f).trace.re) ≤
        (2 : ℝ) ^ 121 * blockDefect law.point M X := by
  classical
  have hρ : (X * X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose X
  obtain ⟨W, hW, hmin⟩ := ensemble_minimizer (X * X) hρ (abstainingCosts law.point M) none
  have h := sharp_abstaining_ensemble_bound law val hcoll B hB M hM havg hX W hW hmin
  let f₀ : Q → A := fun _ => Classical.choice (inferInstance : Nonempty A)
  let T (f : Q → A) := W (some f) + if f = f₀ then W none else 0
  have hT : Ensemble (X * X) T := by
    refine ⟨fun f => (hW.1 _).add ?_, ?_⟩
    · split
      · exact hW.1 _
      · exact Matrix.PosSemidef.zero
    · simp only [T, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
      rw [add_comm, ← Fintype.sum_option]
      exact hW.2
  refine ⟨T, hT, le_trans ?_ h⟩
  have hE := (abstaining_table_is_effect law.point law.point_nonneg law.point_total M hM f₀).2
  have hbound := Comparison.re_trace_mul_nonneg hE (hW.1 none)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at hbound
  let C := abstainingCosts law.point M
  have he (f : Q → A) : (C (some f) * T f).trace.re =
      (C (some f) * W (some f)).trace.re +
        if f = f₀ then (C (some f₀) * W none).trace.re else 0 := by
    by_cases hf : f = f₀
    · subst f; simp [T, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    · simp [T, hf]
  change (∑ f, (C (some f) * T f).trace.re) ≤ _
  simp only [he, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  exact add_le_add_right hbound _

omit [Fintype S] [Fintype G] in
open scoped Classical in
theorem sharp_defect_point_ensembles
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (W : Q → A → Matrix N N ℂ) (hW : ∀ x, Ensemble (X * X) (W x)) :
    blockDefect p M X ≤ 2 * ∑ x, p x * ensembleCost (fun a => 1 - M x a) (W x) := by
  classical
  have h (x : Q) : ∃ P : A → Matrix N N ℂ,
      Comparison.IsPOVM P ∧ ∀ a, X * P a * X = W x a := by
    obtain ⟨P, hp, hs⟩ := realize_ensemble (W x) (hW x).1
    rw [(hW x).2, CFC.sqrt_mul_self _ hX.nonneg] at hs
    exact ⟨P, hp, hs⟩
  choose P hP hdec using h
  have hl := blockDefect_le_original_loss p hp hp₁ hX M P hM hP
  have he (x : Q) : Comparison.dsq X (M x) (P x) =
      ensembleCost (fun a => 1 - M x a) (W x) := by
    unfold Comparison.dsq ensembleCost
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
      sum_sub_distrib, ← Complex.re_sum, ← Matrix.trace_sum, (hW x).2]
    simp only [← hdec, Matrix.trace_mul_comm X, Matrix.mul_assoc]
  simpa only [he] using hl

omit [Fintype S] [Fintype G] in
open scoped Classical in
noncomputable def pointEnsembleOptimum (p : Q → ℝ)
    (M : Q → A → Matrix N N ℂ) (ρ : Matrix N N ℂ) : ℝ :=
  ∑ x, p x * sInf {r | ∃ W, Ensemble ρ W ∧
    ensembleCost (fun a => 1 - M x a) W = r}

omit [Fintype S] [Fintype G] in
open scoped Classical in
theorem sharp_defect_le_point_optimum
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    {X : Matrix N N ℂ} (hX : X.PosSemidef) :
    blockDefect p M X ≤ 2 * pointEnsembleOptimum p M (X * X) := by
  classical
  have hρ : (X * X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose X
  let a₀ := Classical.choice (inferInstance : Nonempty A)
  choose W hW hopt using fun x => ensemble_minimizer (X * X) hρ (fun a => 1 - M x a) a₀
  have ht (x : Q) :
      sInf {r | ∃ T, Ensemble (X * X) T ∧ ensembleCost (fun a => 1 - M x a) T = r} =
        ensembleCost (fun a => 1 - M x a) (W x) := by
    refine IsLeast.csInf_eq ⟨⟨W x, hW x, rfl⟩, ?_⟩
    rintro r ⟨T, hT, rfl⟩
    exact hopt x T hT
  simpa only [pointEnsembleOptimum, ht] using sharp_defect_point_ensembles p hp hp₁ M hM hX W hW

omit [Fintype S] [Fintype G] [Nonempty A] in
open scoped Classical in
noncomputable def tableEnsembleOptimum (p : Q → ℝ)
    (M : Q → A → Matrix N N ℂ) (ρ : Matrix N N ℂ) : ℝ :=
  sInf {r | ∃ W, Ensemble ρ W ∧
    ensembleCost (fun f => abstainingCosts p M (some f)) W = r}

set_option maxHeartbeats 400000 in
-- The two independently attained optimization definitions use different outcome types.
open scoped Classical in
theorem sharp_ensemble_optima
    (law : CommonBlockLaw S Q) (val : S → Q → G → A)
    (hcoll : ∀ b z g k, val b z g ≠ val b z k →
      (∑ x, if val b x g = val b x k then law.joint b z x else 0) ≤
        (∑ x, law.joint b z x) / 2)
    (B : S → G → Matrix N N ℂ) (hB : ∀ b, Comparison.IsPOVM (B b))
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ b, (law.marginal b x : ℂ) •
        ∑ g ∈ univ.filter (fun g => val b x g = a), B b g) =
      (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.PosSemidef) :
    let b := (2 : ℝ) ^ 121 * blockDefect law.point M X
    tableEnsembleOptimum law.point M (X * X) ≤ b ∧
      b ≤ (2 : ℝ) ^ 122 * pointEnsembleOptimum law.point M (X * X) := by
  classical
  dsimp only
  obtain ⟨W, hW, hWcost⟩ := sharp_simultaneous_prediction law val hcoll B hB M hM havg hX
  have hρ : (X * X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose X
  let f₀ : Q → A := fun _ => Classical.choice (inferInstance : Nonempty A)
  let C := fun f => abstainingCosts law.point M (some f)
  obtain ⟨V, hV, hmin⟩ := ensemble_minimizer (X * X) hρ C f₀
  have hT : tableEnsembleOptimum law.point M (X * X) = ensembleCost C V := by
    unfold tableEnsembleOptimum
    refine IsLeast.csInf_eq ⟨⟨V, hV, rfl⟩, ?_⟩
    rintro r ⟨T, hT, rfl⟩
    exact hmin T hT
  constructor
  · exact hT.le.trans ((hmin W hW).trans hWcost)
  · have h := sharp_defect_le_point_optimum law.point law.point_nonneg law.point_total M hM hX
    calc
      _ ≤ (2 : ℝ) ^ 121 * (2 * pointEnsembleOptimum law.point M (X * X)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [← mul_assoc, ← pow_succ]

end Papers.LowTotalDegree.BCSHalting
