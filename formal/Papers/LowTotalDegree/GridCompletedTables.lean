module

public import Papers.LowTotalDegree.GridOptimalResidual
import Mathlib.Tactic

/-! Turn any bounded grid abstaining cost into one completed table
ensemble, without any state change. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators MatrixOrder ComplexOrder

variable {Q A N : Type} [Fintype Q] [Fintype A] [Fintype N] [Nonempty A]

open scoped Classical in
/-- Assign unused mass to one fixed table. The added cost is at most
the true abstaining trace, without introducing further constants. -/
theorem grid_complete_abstaining_tables
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    {ρ : Matrix N N ℂ} (W : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble ρ W) :
    ∃ T : (Q → A) → Matrix N N ℂ, Ensemble ρ T ∧
      (∑ f, (abstainingCosts p M (some f) * T f).trace.re) ≤
        (∑ f, (abstainingCosts p M (some f) * W (some f)).trace.re) + (W none).trace.re := by
  let f₀ : Q → A := fun _ => Classical.choice (inferInstance : Nonempty A)
  let T (f : Q → A) := W (some f) + if f = f₀ then W none else 0
  have hT : Ensemble ρ T := by
    refine ⟨fun f => (hW.1 _).add ?_, ?_⟩
    · split
      · exact hW.1 _
      · exact Matrix.PosSemidef.zero
    · simp only [T, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
      rw [add_comm, ← Fintype.sum_option]
      exact hW.2
  refine ⟨T, hT, ?_⟩
  have hE := (abstaining_table_is_effect p hp hp₁ M hM f₀).2
  have hbound := Comparison.re_trace_mul_nonneg hE (hW.1 none)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at hbound
  let C := abstainingCosts p M
  have he (f : Q → A) : (C (some f) * T f).trace.re =
      (C (some f) * W (some f)).trace.re +
        if f = f₀ then (C (some f₀) * W none).trace.re else 0 := by
    by_cases hf : f = f₀
    · subst f; simp [T, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    · simp [T, hf]
  change (∑ f, (C (some f) * T f).trace.re) ≤ _
  simp only [he, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  exact add_le_add_right hbound _

open scoped Classical in
/-- Finish the ensemble estimate from the exact bounds on the actual
optimal residual and the feasible one-step reweighting. -/
theorem grid_complete_optimized_tables
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (W W' : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble (X * X) W)
    (hW' : Ensemble (X * X) W')
    (hmin : ∀ V, Ensemble (X * X) V → ensembleCost (abstainingCosts p M) W ≤
      ensembleCost (abstainingCosts p M) V)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hM3 : ∀ {B : Type} [Fintype B] (J : Matrix N B ℂ), Jᴴ * J = 1 →
      ∀ (T : Matrix B B ℂ), T.PosDef → (X * X - J * (T * T) * Jᴴ).PosSemidef →
        GridResidualM3 p (fun q a => Jᴴ * M q a * J) T ε) :
    let e := blockDefect p M X
    let s := ∑ f, (abstainingCosts p M (some f) * W (some f)).trace.re
    let s' := ∑ f, (abstainingCosts p M (some f) * W' (some f)).trace.re
    e ≤ 2 * ε →
    s' ≤ 11 * s / 16 + 40 * √(s * ε) + 604 * ε →
    (W' none).trace.re - (W none).trace.re ≤ (√s + √(2 * e)) ^ 2 + 116 * √(s * e) →
    ∃ T : (Q → A) → Matrix N N ℂ, Ensemble (X * X) T ∧
      (∑ f, (abstainingCosts p M (some f) * T f).trace.re) ≤ (2 : ℝ) ^ 130 * ε := by
  let e := blockDefect p M X
  let s := ∑ f, (abstainingCosts p M (some f) * W (some f)).trace.re
  let s' := ∑ f, (abstainingCosts p M (some f) * W' (some f)).trace.re
  let Z := CFC.sqrt (W none)
  dsimp only
  intro he hboost habst
  have hm := hmin W' hW'
  have hc (T : Option (Q → A) → Matrix N N ℂ) :
      ensembleCost (abstainingCosts p M) T =
        (T none).trace.re / 8 + ∑ f, (abstainingCosts p M (some f) * T (some f)).trace.re := by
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
  have hs : 0 ≤ s := sum_nonneg fun f _ => Comparison.re_trace_mul_nonneg
    (abstaining_table_is_effect p hp hp₁ M hM f).1 (hW.1 _)
  have h₁ : s ≤ 13 * s / 16 + 62 * √(s * ε) + 605 * ε :=
    optimal_cost_bound hs hε he hboost habst hopt
  have h₂ := optimum_error hs hε h₁
  have hres := grid_optimal_residual_mass p hp hp₁ M hM hX W hW hmin hε hM3
  have hdz : 0 ≤ blockDefect p M Z :=
    blockDefect_nonneg p hp₁ hp M (fun x a => CFC.sqrt (M x a))
      (fun x a => (CFC.sqrt_nonneg _).posSemidef.isHermitian)
      (fun x a => CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg) (fun x => (hM x).2) Z
  have hfinal := (residual_and_table_error hs hdz hε he h₂ hres.2 hres.1).2
  obtain ⟨T, hT, hcost⟩ := grid_complete_abstaining_tables p hp hp₁ M hM W hW
  exact ⟨T, hT, hcost.trans hfinal⟩

end Papers.LowTotalDegree.Grid
