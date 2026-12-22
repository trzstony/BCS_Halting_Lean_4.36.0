module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitMarginals
public import Papers.LowTotalDegree.ProjectionPCPShortLaw
import Mathlib.Tactic

/-! Exact losses on the two designated clause equations and on the
designated half of equality constraints, under the actual hidden draw. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortFieldConditioning

open Finset ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitLaw ProjectionPCPFieldBitLawLinear
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open BCSHalting.RecoveryPuncturedDesign
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "Row" => Constraint (Width k : Name F m ℓ s → Type)

def designatedEquality (f : Draw F m ℓ s → Row → ℝ) : ℝ :=
  average C (fun r => equalityAverage basis C r (f r))

def clauseSum (f : Draw F m ℓ s → Row → ℝ) : ℝ :=
  average C (fun r => match clausePair basis C read hs hRead sign r with
    | none => 0
    | some (p, z) => f r p + f r z)

theorem designatedEquality_le (f : Draw F m ℓ s → Row → ℝ) (hf : ∀ r c, 0 ≤ f r c) :
    designatedEquality basis C f ≤ 2 * constraintAverage basis C read hs hRead sign f := by
  unfold designatedEquality constraintAverage
  rw [← drawAverage_scale]
  apply drawAverage_mono C
  intro r
  have hEq : 0 ≤ equalityAverage basis C r (f r) := by
    rw [equalityAverage, Fintype.expect_eq_sum_div_card]
    exact div_nonneg (sum_nonneg (fun v _ => hf r (equalityConstraint basis C r v)))
      (Nat.cast_nonneg _)
  cases hc : clausePair basis C read hs hRead sign r with
  | none => rw [sampledConstraint_none basis C read hs hRead sign r _ hc]; linarith
  | some p =>
    obtain ⟨p, z⟩ := p
    rw [sampledConstraint_some basis C read hs hRead sign r _ p z hc]
    linarith only [hf r p, hf r z]

theorem clauseSum_le (f : Draw F m ℓ s → Row → ℝ) (hf : ∀ r c, 0 ≤ f r c) :
    clauseSum basis C read hs hRead sign f ≤
      4 * constraintAverage basis C read hs hRead sign f := by
  unfold clauseSum constraintAverage
  rw [← drawAverage_scale]
  apply drawAverage_mono C
  intro r
  have hEq : 0 ≤ equalityAverage basis C r (f r) := by
    rw [equalityAverage, Fintype.expect_eq_sum_div_card]
    exact div_nonneg (sum_nonneg (fun v _ => hf r (equalityConstraint basis C r v)))
      (Nat.cast_nonneg _)
  cases hc : clausePair basis C read hs hRead sign r with
  | none => rw [sampledConstraint_none basis C read hs hRead sign r _ hc]; linarith
  | some p =>
    obtain ⟨p, z⟩ := p
    rw [sampledConstraint_some basis C read hs hRead sign r _ p z hc]
    linarith only [hEq]

omit [Algebra Bit F] in
theorem left_endpoint_le (f : Draw F m ℓ s → Name F m ℓ s → ℝ) (hf : ∀ r i, 0 ≤ f r i) :
    average C (fun r => f r (left C r)) ≤ 2 * endpointAverage C f := by
  unfold endpointAverage
  rw [← drawAverage_scale]
  apply drawAverage_mono C
  intro r
  linarith only [hf r (right C r)]

end Papers.LowTotalDegree.ProjectionPCPShortFieldConditioning
