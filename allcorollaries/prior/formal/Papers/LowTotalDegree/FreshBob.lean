module

public import Papers.LowTotalDegree.ResidualBoost
import Mathlib.Tactic

/-! The auxiliary fresh-block strategy in Section 5 has a genuine POVM on each input point. -/

@[expose] public section

namespace Papers.LowTotalDegree.ResidualBoost

open Matrix Finset FilterIteration Comparison
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {Z S n : Type*} [Fintype Z] [DecidableEq Z] [Fintype S] [Fintype n] [DecidableEq n]
variable {μ : Finset Z → ℝ}

/-- The conditional law of a fresh block when Bob receives the point. -/
noncomputable def freshWeight (μ : Finset Z → ℝ) (x : Z) (b : Finset Z) : ℝ :=
  Fintype.card Z * queryWeight μ (b, x)

lemma freshWeight_nonneg (hμ : IsPairLaw μ) (x : Z) (b : Finset Z) : 0 ≤ freshWeight μ x b :=
  mul_nonneg (Nat.cast_nonneg _) (query_nonneg hμ (b, x))

lemma freshWeight_sum (hμ : IsPairLaw μ) (x : Z) : ∑ b, freshWeight μ x b = 1 := by
  have hn : (Fintype.card Z : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card Z ≠ 0 by have := hμ.two_le_card; omega)
  unfold freshWeight
  rw [← Finset.mul_sum]
  change (Fintype.card Z : ℝ) *
    (∑ b, μ b * ((if x ∈ b then (1 : ℝ) else 0) / b.card)) = _
  rw [hμ.marginal_eq, mul_one_div, div_self hn]

/-- Average Alice's point predictions over a fresh block containing the point. -/
noncomputable def freshBob (μ : Finset Z → ℝ) (A : Finset Z × Z → S → Matrix n n ℂ)
    (x : Z) (a : S) : Matrix n n ℂ :=
  ∑ b, (freshWeight μ x b : ℂ) • A (b, x) a

lemma freshBob_isPOVM (hμ : IsPairLaw μ) {A : Finset Z × Z → S → Matrix n n ℂ}
    (hA : ∀ j, IsPOVM (A j)) (x : Z) : IsPOVM (freshBob μ A x) := by
  refine ⟨fun a => posSemidef_sum _ fun b _ => ?_, ?_⟩
  · exact (hA (b, x)).1 a |>.smul (by exact_mod_cast freshWeight_nonneg hμ x b)
  · unfold freshBob
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, (hA _).2]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, freshWeight_sum hμ, Complex.ofReal_one, one_smul]

private lemma dsq_freshBob (hμ : IsPairLaw μ) (A : Finset Z × Z → S → Matrix n n ℂ)
    (X : Matrix n n ℂ) (s : Finset Z) (x : Z) :
    dsq X (A (s, x)) (freshBob μ A x) =
      ∑ b, freshWeight μ x b * dsq X (A (s, x)) (A (b, x)) := by
  unfold dsq freshBob
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [freshWeight_sum hμ, one_mul, Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- The exact loss of the auxiliary fresh-block experiment is the ordinary block-law loss
against the corresponding averaged Bob POVM. -/
theorem freshLoss_eq_freshBob (hμ : IsPairLaw μ) (A : Finset Z × Z → S → Matrix n n ℂ)
    (X : Matrix n n ℂ) :
    freshLoss (pairCoupling hμ) A X =
      ∑ j : Finset Z × Z, queryWeight μ j * dsq X (A j) (freshBob μ A j.2) := by
  unfold freshLoss
  rw [pairCoupling_freshLaw hμ (fun j k => dsq X (A j) (A k)), Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
  rw [dsq_freshBob hμ A X s x]
  rfl

end Papers.LowTotalDegree.ResidualBoost
