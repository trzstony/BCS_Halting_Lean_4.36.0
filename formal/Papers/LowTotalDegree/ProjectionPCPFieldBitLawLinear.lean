module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitLaw
import Mathlib.Tactic

/-! Positive linearity of the literal short projection-game sampling law:
all uses refer to the same original hidden field draw. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitLawLinear

open Finset ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFieldBitDraw ProjectionPCPFieldBitLaw
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open BCSHalting RecoveryPuncturedDesign
open scoped BigOperators

private theorem expect_mono_real {I : Type} (u : Finset I) {f g : I → ℝ}
    (h : ∀ i ∈ u, f i ≤ g i) : u.expect f ≤ u.expect g := by
  simp only [Finset.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s k : ℕ}
variable (C : Config F m ℓ q)

theorem drawAverage_mono {f g : Draw F m ℓ s → ℝ} (h : ∀ r, f r ≤ g r) :
    average C f ≤ average C g := by
  unfold average fieldAverage lineAverage innerAverage curveAverage jobAverage
  repeat' first
    | apply div_le_div_of_nonneg_right _ (by norm_num)
    | apply add_le_add
    | apply expect_mono_real
      intro _ _
    | exact h _

theorem drawAverage_add (f g : Draw F m ℓ s → ℝ) :
    average C (fun r => f r + g r) = average C f + average C g := by
  unfold average fieldAverage lineAverage innerAverage curveAverage jobAverage
  simp only [Finset.expect_add_distrib]
  ring

theorem drawAverage_scale (a : ℝ) (f : Draw F m ℓ s → ℝ) :
    average C (fun r => a * f r) = a * average C f := by
  unfold average fieldAverage lineAverage innerAverage curveAverage jobAverage
  simp only [← Finset.mul_expect]
  ring

def endpointAverage (f : Draw F m ℓ s → Name F m ℓ s → ℝ) : ℝ :=
  average C fun r => (f r (left C r) + f r (right C r)) / 2

variable [Algebra Bit F] (basis : F ≃ₗ[Bit] (Fin k → Bit))
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "Row" => Constraint (Width k : Name F m ℓ s → Type)

theorem constraintAverage_mono {f g : Draw F m ℓ s → Row → ℝ}
    (h : ∀ r c, f r c ≤ g r c) :
    constraintAverage basis C read hs hRead sign f ≤
      constraintAverage basis C read hs hRead sign g := by
  unfold constraintAverage
  apply drawAverage_mono C
  intro r
  have he : equalityAverage basis C r (f r) ≤ equalityAverage basis C r (g r) :=
    expect_mono_real _ (fun v _ => h r (equalityConstraint basis C r v))
  cases hc : clausePair basis C read hs hRead sign r with
  | none => simpa only [sampledConstraint_none basis C read hs hRead sign r _ hc] using he
  | some p =>
    obtain ⟨p, z⟩ := p
    simp only [sampledConstraint_some basis C read hs hRead sign r _ p z hc]
    linarith only [he, h r p, h r z]

theorem constraintAverage_add (f g : Draw F m ℓ s → Row → ℝ) :
    constraintAverage basis C read hs hRead sign (fun r c => f r c + g r c) =
      constraintAverage basis C read hs hRead sign f +
        constraintAverage basis C read hs hRead sign g := by
  unfold constraintAverage
  rw [← drawAverage_add]
  apply congrArg (average C)
  funext r
  simp only [sampledConstraint, equalityAverage, Finset.expect_add_distrib]
  split <;> ring

theorem constraintAverage_scale (a : ℝ) (f : Draw F m ℓ s → Row → ℝ) :
    constraintAverage basis C read hs hRead sign (fun r c => a * f r c) =
      a * constraintAverage basis C read hs hRead sign f := by
  unfold constraintAverage
  rw [← drawAverage_scale]
  apply congrArg (average C)
  funext r
  simp only [sampledConstraint, equalityAverage, ← Finset.mul_expect]
  split <;> ring

theorem occurrenceAverage_mono {f g : Draw F m ℓ s → (c : Row) → Fin c.kind.arity → ℝ}
    (h : ∀ r c i, f r c i ≤ g r c i) :
    occurrenceAverage basis C read hs hRead sign f ≤
      occurrenceAverage basis C read hs hRead sign g :=
  constraintAverage_mono C basis read hs hRead sign
    (fun r c => expect_mono_real _ (fun i _ => h r c i))

theorem occurrenceAverage_add (f g : Draw F m ℓ s → (c : Row) → Fin c.kind.arity → ℝ) :
    occurrenceAverage basis C read hs hRead sign (fun r c i => f r c i + g r c i) =
      occurrenceAverage basis C read hs hRead sign f +
        occurrenceAverage basis C read hs hRead sign g := by
  simp only [occurrenceAverage, Finset.expect_add_distrib, constraintAverage_add]

theorem occurrenceAverage_scale (a : ℝ) (f : Draw F m ℓ s → (c : Row) → Fin c.kind.arity → ℝ) :
    occurrenceAverage basis C read hs hRead sign (fun r c i => a * f r c i) =
      a * occurrenceAverage basis C read hs hRead sign f := by
  simp only [occurrenceAverage, ← Finset.mul_expect, constraintAverage_scale]

end Papers.LowTotalDegree.ProjectionPCPFieldBitLawLinear

