module

public import Papers.LowTotalDegree.BCSHalting.ConcreteComparisonVerifier
public import Papers.LowTotalDegree.BCSHalting.ComparisonGapScalars

/-! The comparison score of the original verifier is the scalar average
of the auxiliary fixed-fiber games. Restriction never enlarges the player's
actual question: the derived measurements are pulled back along the
public-question maps. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ConcreteComparisonVerifier

open QuantumParallelRepetition ComparisonRowSampling ComparisonOperatorCauchy SampledComparisonGame
open ThreeVariableVerifierCore
open scoped BigOperators

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] {b k : ℕ}

variable (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b)
  {G : Game (Equation (Variable (F := F) D)) (Variable (F := F) D) Answer Bool}

/-- The derived strategy only queries the given strategy at the equation
and at the actual variable name. It uses the same state and operators. -/
noncomputable def onFiber (S : Strategy G) (o : Outer F) :
    Strategy (ComparisonFiberGame.fiber (b := b) D o.1.val) :=
  reindex _ S (sendRow D hb o) (sendVar D hb o)

theorem onFiber_score (S : Strategy G) (o : Outer F) :
    (onFiber D hb S o).winProbability =
      ∑ a : PositionedRow X Y F b k, ComparisonFiberGame.mass D a *
        pairScore S (sendRow D hb o a.2) ((sendRow D hb o a.2).1 a.1) := by
  let val (w : Row X Y F b k) (j : Key X Y F b k) := ∑ a, ∑ bit,
    if (ComparisonFiberGame.fiber (b := b) D o.1.val).predicate w j a bit = true then
      (onFiber D hb S o).outcomeProbability w j a bit else 0
  change (∑ w, ∑ j, pushedWeight (ComparisonFiberGame.mass D) Prod.snd
    (fun a : PositionedRow X Y F b k => name (AffineGameReuse.paddedLinear D) a.2 a.1) w j *
    val w j) = _
  rw [sum_pushedWeight]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  unfold pairScore val
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro bit _
  rw [accept_slot_eq _ (sendRow_injective D hb o a.2)]
  congr 1
  simp only [ComparisonFiberGame.fiber, SampledComparisonGame.game, ComparisonFiberGame.slot_name]
  rfl

/-- The conditional comparison score for the arbitrary full-verifier
strategy: use its original measurements on the common question space. -/
noncomputable def comparisonScore (S : Strategy G) : ℝ :=
  ∑ a, (sampler D hb).mass a * pairScore S ((sampler D hb).row a)
    (((sampler D hb).row a).1 ((sampler D hb).slot a))

theorem comparisonScore_eq (S : Strategy G) :
    comparisonScore D hb S = ∑ o : Outer F, outerMass o * (onFiber D hb S o).winProbability := by
  rw [comparisonScore, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro o _
  simp only [onFiber_score, sampler, mass, Finset.mul_sum, mul_assoc]

/-- The exact Section 9 numerical inequalities without providing the
verifier's hidden trace index, spare coordinate, or slot to either player. -/
theorem legal_comparison_bounds (S : Strategy G) (hS : GameDilation.IsProjective S)
    (hl : ∀ e a, parity3 a ≠ e.2 → (S.aliceMeasurement e).effect a = 0) :
    let u := 2 * comparisonScore D hb S - 1
    let τ := √(entangledValue (AffineGameReuse.asGame D hb))
    1 - τ ≤ (10 + 4 * Real.sqrt 3) * (1 - comparisonScore D hb S) ∧
      2455 * u ^ 2 + 3267 * u - 4378 ≤ 1920 * τ := by
  dsimp only
  let c (o : Outer F) := (onFiber D hb S o).winProbability
  let ζ (o : Outer F) := 1 - c o
  let u (o : Outer F) := 2 * c o - 1
  let τ := √(entangledValue (AffineGameReuse.asGame D hb))
  have h (o : Outer F) := ComparisonFiberGame.fiber_legal_comparison D hb o.1.property
    (onFiber D hb S o) (reindex_projective _ S hS _ _)
    (fun w a hw => hl (sendRow D hb o w) a hw)
  have hh := ComparisonAveraging.finite_average outerMass ζ u
    (fun o => by unfold outerMass; positivity)
    outerMass_normalized τ (fun o => by dsimp [u, ζ]; ring)
    (fun o => (h o).1) (fun o => (h o).2)
  have hz : ComparisonAveraging.avg outerMass ζ = 1 - comparisonScore D hb S := by
    rw [comparisonScore_eq]
    simp only [ComparisonAveraging.avg, ζ, mul_sub, Finset.sum_sub_distrib, mul_one,
      outerMass_normalized, c]
  have he : ComparisonAveraging.avg outerMass u = 2 * comparisonScore D hb S - 1 := by
    rw [hh.1, hz]
    ring
  simpa only [hz, he] using hh.2

end Papers.LowTotalDegree.BCSHalting.ConcreteComparisonVerifier
