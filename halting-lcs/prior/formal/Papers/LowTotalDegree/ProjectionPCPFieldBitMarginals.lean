module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitLawLinear
import Mathlib.Tactic

/-! The exact occurrence-name marginal is dominated by twice the
reference law of a uniform endpoint of the original field draw. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitMarginals

open Finset ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFieldBitDraw ProjectionPCPFieldBitLaw ProjectionPCPFieldBitLawLinear
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open BCSHalting RecoveryPuncturedDesign
open scoped BigOperators

private theorem expect_le_const {I : Type} [Fintype I] [Nonempty I]
    (f : I → ℝ) (c : ℝ) (h : ∀ i, f i ≤ c) : (𝔼 i, f i) ≤ c := by
  rw [← Fintype.expect_const (ι := I) c]
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "Row" => Constraint (Width k : Name F m ℓ s → Type)

theorem parity_position_name (r : Draw F m ℓ s) (v : Point (Width k (right C r)) Bit)
    (i : Fin (equalityConstraint basis C r v).kind.arity) :
    ((equalityConstraint basis C r v).position i).1 = left C r ∨
      ((equalityConstraint basis C r v).position i).1 = right C r := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Algebra Bit F] in
private theorem slot_nonempty (c : Row) : Nonempty (Fin c.kind.arity) := by
  have hp : 0 < c.kind.arity := by cases c.kind <;> simp only [Kind.arity] <;> decide
  exact ⟨⟨0, hp⟩⟩

theorem occurrence_name_le_twice_endpoint (hk : 2 ≤ k)
    (f : Draw F m ℓ s → Name F m ℓ s → ℝ) (hf : ∀ r i, 0 ≤ f r i) :
    occurrenceAverage basis C read hs hRead sign (fun r c i => f r (c.position i).1) ≤
      2 * endpointAverage C f := by
  unfold occurrenceAverage constraintAverage endpointAverage
  rw [← drawAverage_scale]
  apply drawAverage_mono C
  intro r
  let bound := f r (left C r) + f r (right C r)
  let evalRow (c : Row) := 𝔼 i : Fin c.kind.arity, f r (c.position i).1
  have hrow (c : Row) (h : ∀ i, (c.position i).1 = left C r ∨
      (c.position i).1 = right C r) : evalRow c ≤ bound := by
    let _ := slot_nonempty c
    apply expect_le_const
    intro i
    rcases h i with he | he
    · rw [he]
      exact le_add_of_nonneg_right (hf r (right C r))
    · rw [he]
      exact le_add_of_nonneg_left (hf r (left C r))
  have hv : Nonempty (Point (Width k (right C r)) Bit) := by
    let v : Fin k → Bit := fun _ => 1
    have hv : v ≠ 0 := by
      intro h
      exact one_ne_zero (congrFun h ⟨0, by omega⟩)
    exact ⟨⟨v, hv⟩⟩
  let _ := hv
  have hEq : equalityAverage basis C r evalRow ≤ bound :=
    expect_le_const _ _ fun v => hrow _ (parity_position_name basis C r v)
  have hObs : sampledConstraint basis C read hs hRead sign r evalRow ≤ bound := by
    cases hc : clausePair basis C read hs hRead sign r with
    | none => simpa only [sampledConstraint_none basis C read hs hRead sign r _ hc] using hEq
    | some p =>
      obtain ⟨p, z⟩ := p
      obtain ⟨hp, hz⟩ := clausePair_position_name basis C read hs hRead sign r p z hc
      rw [sampledConstraint_some basis C read hs hRead sign r _ p z hc]
      linarith only [hEq, hrow p (fun i => Or.inl (hp i)), hrow z (fun i => Or.inl (hz i))]
  exact hObs.trans_eq (by dsimp only [bound]; ring)

end Papers.LowTotalDegree.ProjectionPCPFieldBitMarginals

