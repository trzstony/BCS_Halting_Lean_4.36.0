module

public import Papers.LowTotalDegree.RevisedTensor.ResidualDefect
public import Papers.LowTotalDegree.RevisedTensor.RankOneExtraction
import Mathlib.Tactic

/-! Finite residual extraction until the total predictive mass reaches the threshold. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {Q A N S G : Type*} [Fintype Q] [Fintype A] [Fintype N]
  [Fintype S] [Fintype G] [Nonempty A]

/-- Agreement against a fixed table on an unnormalized conditional state. -/
noncomputable def tableScore (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (g : Q → A) (T : Matrix N N ℂ) : ℝ :=
  ∑ x, p x * (M x (g x) * T).trace.re

omit [Fintype A] [Nonempty A] in
theorem tableScore_add (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (g : Q → A) (T U : Matrix N N ℂ) :
    tableScore p M g (T + U) = tableScore p M g T + tableScore p M g U := by
  simp only [tableScore, Matrix.trace_add, Complex.add_re, mul_add,
    Finset.sum_add_distrib]

omit [Fintype A] [Nonempty A] in
theorem tableScore_outer (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (g : Q → A) (u : N → ℂ) (r : ℝ) :
    tableScore p M g ((r : ℂ) • vecMulVec u (star u)) =
      r * ∑ x, p x * realForm (M x (g x)) u u := by
  simp only [tableScore, Matrix.mul_smul, Matrix.mul_vecMulVec, Matrix.trace_smul,
    Matrix.trace_vecMulVec, realForm, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum, mul_left_comm r]
  exact sum_congr rfl fun _ _ => by rw [dotProduct_comm]

set_option maxHeartbeats 500000 in
-- This strong induction changes the actual residual operator at each extraction.
open scoped Classical in
theorem extract_partial_ensemble
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.PosSemidef) (ht : (X * X).trace.re = 1)
    (hδ : blockDefect law.point M X ≤ (1 / 100000 : ℝ) ^ 8 / 16) :
    ∃ F : (Q → A) → Matrix N N ℂ, (∀ g, (F g).PosSemidef) ∧
      (X * X - ∑ g, F g).PosSemidef ∧
      (1 / 100000 : ℝ) ^ 8 / 16 ≤ (∑ g, F g).trace.re ∧
      ∀ g, (3 / 4 : ℝ) * (F g).trace.re ≤ tableScore law.point M g (F g) := by
  let ok (F : (Q → A) → Matrix N N ℂ) :=
    (∀ g, (F g).PosSemidef) ∧ (X * X - ∑ g, F g).PosSemidef ∧
      ∀ g, (3 / 4 : ℝ) * (F g).trace.re ≤ tableScore law.point M g (F g)
  let rnk (F : (Q → A) → Matrix N N ℂ) := (X * X - ∑ g, F g).rank
  let enough (F : (Q → A) → Matrix N N ℂ) :=
    (1 / 100000 : ℝ) ^ 8 / 16 ≤ (∑ g, F g).trace.re
  have go (k : ℕ) : ∀ F, rnk F = k → ok F → ∃ E, ok E ∧ enough E := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro F hk hF
      by_cases hdone : enough F
      · exact ⟨F, hF, hdone⟩
      · let σ := ∑ g, F g
        let Z := CFC.sqrt (X * X - σ)
        have hσ : σ.PosSemidef := Matrix.posSemidef_sum _ fun g _ => hF.1 g
        have hlow : σ.trace.re < (1 / 100000 : ℝ) ^ 8 / 16 := lt_of_not_ge hdone
        obtain ⟨u, g, huRange, hu, hpred⟩ := residual_prediction law f B hB hcoll M hM havg
          hX ht hσ hF.2.1 hlow hδ
        have hu0 : u ≠ 0 := by
          intro h
          simp [h, realForm] at hu
        have hZ : Z.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
        obtain ⟨r, hr, hpos, hrank⟩ := extract_rank_one hZ hu0 huRange
        let T := (r : ℂ) • vecMulVec u (star u)
        let F' (v : Q → A) := F v + if v = g then T else 0
        have hZsq : Z * Z = X * X - σ := CFC.sqrt_mul_sqrt_self _ hF.2.1.nonneg
        have hT : T.PosSemidef := by
          change (r • vecMulVec u (star u)).PosSemidef
          exact (Matrix.posSemidef_vecMulVec_self_star u).smul hr.le
        have hsum : ∑ v, F' v = σ + T := by
          simp only [F', Finset.sum_add_distrib, σ, Finset.sum_ite_eq', mem_univ, ite_true]
        have hrem : X * X - ∑ v, F' v = Z * Z - T := by
          rw [hsum, hZsq, sub_sub]
        have hTtr : T.trace.re = r := by
          have hun : (star u ⬝ᵥ u).re = 1 := by
            simpa only [realForm, Matrix.one_mulVec] using hu
          simp only [T, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rw [dotProduct_comm, hun, mul_one]
        have hTF : (3 / 4 : ℝ) * T.trace.re ≤ tableScore law.point M g T := by
          rw [hTtr, tableScore_outer, mul_comm (3 / 4 : ℝ)]
          exact mul_le_mul_of_nonneg_left hpred.le hr.le
        have hnew : ok F' := by
          refine ⟨?_, by rw [hrem]; exact hpos, ?_⟩
          · intro v
            by_cases hv : v = g
            · simp only [F', hv, ite_true]
              exact (hF.1 g).add hT
            · simpa only [F', hv, ite_false, add_zero] using hF.1 v
          · intro v
            by_cases hv : v = g
            · subst v
              simp only [F', ite_true, tableScore_add, Matrix.trace_add, Complex.add_re, mul_add]
              exact add_le_add (hF.2.2 g) hTF
            · simpa only [F', hv, ite_false, add_zero] using hF.2.2 v
        have hlt : rnk F' < k := by
          rw [← hk]
          change (X * X - ∑ v, F' v).rank < (X * X - σ).rank
          rw [hrem, ← hZsq]
          exact hrank
        exact ih (rnk F') hlt F' rfl hnew
  let O : (Q → A) → Matrix N N ℂ := fun _ => 0
  have hO : ok O := by
    refine ⟨fun _ => Matrix.PosSemidef.zero, ?_, ?_⟩
    · simpa only [O, sum_const_zero, sub_zero, hX.isHermitian.eq] using
        Matrix.posSemidef_conjTranspose_mul_self X
    · intro g
      simp [O, tableScore]
  obtain ⟨E, hE, hm⟩ := go (rnk O) O rfl hO
  exact ⟨E, hE.1, hE.2.1, hm, hE.2.2⟩

end Papers.LowTotalDegree.RevisedTensor
