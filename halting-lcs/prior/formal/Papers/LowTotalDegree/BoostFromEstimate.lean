module

public import Papers.LowTotalDegree.BlockConstants
public import Papers.LowTotalDegree.FreshBob
import Mathlib.Tactic

/-! Instantiating the Section 5 boost with the source's Proposition 4.2 exponent. -/

@[expose] public section

namespace Papers.LowTotalDegree.ResidualBoost

open Matrix Finset _root_.Papers.LowTotalDegree.Filter FilterIteration Comparison EndToEnd
open scoped ComplexOrder

variable {n Z S G L : Type*} [Fintype n] [DecidableEq n] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype G] [Fintype L]

/-- Ordinary operator first-estimate interface for a fixed Alice block measurement.
Bob may use any point POVM, including the fresh-block strategy used in the boost. -/
def InitialEstimate (μ : Finset Z → ℝ) (A : Finset Z × Z → S → Matrix n n ℂ)
    (ev : L → Z → S) (R : ℝ) : Prop :=
  ∀ (V : Matrix n n ℂ) (N : Z → S → Matrix n n ℂ), V.PosSemidef →
    (V * V).trace.re = 1 → (∀ x, IsPOVM (N x)) →
    ∃ F : L → Matrix n n ℂ, IsPOVM F ∧ eX (queryWeight μ) Prod.snd A ev V F ≤
      initialConstant R *
        (∑ j : Finset Z × Z, queryWeight μ j * dsq V (A j) (N j.2)) ^ (1 / 16 : ℝ)

/-- Given the first estimate for a normalized strategy with the actual block law, the source's
boost produces a predictor at linear error on the original coefficient matrix of the analysis. -/
theorem boost_from_initialEstimate [Nonempty L] {μ : Finset Z → ℝ} (hμ : IsPairLaw μ)
    (E : Finset Z → G → Matrix n n ℂ)
    (hE : ∀ b, IsProjMeas (E b)) (horth : ∀ b g g', g ≠ g' → E b g * E b g' = 0)
    (loc : G → Z → S) (ev : L → Z → S) {χ δ R : ℝ} (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1 / 2)
    (hlegal : ∀ b g P x, μ b ≠ 0 → E b g ≠ 0 → x ∈ b → loc g x ≠ ev P x →
      ((b.filter fun z => loc g z = ev P z).card : ℝ) ≤ χ * ((b.card : ℝ) - 1))
    {B : Z → S → Matrix n n ℂ} (hB : ∀ z, IsProjMeas (B z))
    {X : Matrix n n ℂ} (hX : X.PosSemidef)
    (hAB : dAB (queryWeight μ) Prod.snd (fun j => grp loc (E j.1) j.2) B X = 2 * δ)
    (hR : 1 ≤ R) (first : InitialEstimate μ (fun j => grp loc (E j.1) j.2) ev R) :
    ∃ F : L → Matrix n n ℂ, IsPOVM F ∧
      eX (queryWeight μ) Prod.snd (fun j => grp loc (E j.1) j.2) ev X F ≤ boostConstant R * δ := by
  classical
  let A : Finset Z × Z → S → Matrix n n ℂ := fun j => grp loc (E j.1) j.2
  have hA (j : Finset Z × Z) : IsPOVM (A j) := by
    constructor
    · intro a
      exact posSemidef_sum _ fun g _ => (projMeas_isPOVM (hE j.1)).1 g
    · exact (grp_sum loc (E j.1) j.2).trans (hE j.1).2
  refine boost_pair hμ E hE horth loc ev hχ0 hχ hlegal hB hX hAB (accuracyRadius_pos hR) ?_
  intro V hV hV1 hLoss
  change freshLoss (pairCoupling hμ) A V ≤ accuracyRadius R at hLoss
  obtain ⟨F, hF, hErr⟩ := first V (freshBob μ A) hV hV1 (freshBob_isPOVM hμ hA)
  rw [freshLoss_eq_freshBob hμ A] at hLoss
  have h0 : 0 ≤ ∑ j : Finset Z × Z, queryWeight μ j * dsq V (A j) (freshBob μ A j.2) :=
    sum_nonneg fun j _ => mul_nonneg (query_nonneg hμ j)
      (dsq_nonneg hV (hA j) (freshBob_isPOVM hμ hA _))
  exact ⟨F, hF, fixed_accuracy_of_initial hR h0 hLoss hErr⟩

end Papers.LowTotalDegree.ResidualBoost
