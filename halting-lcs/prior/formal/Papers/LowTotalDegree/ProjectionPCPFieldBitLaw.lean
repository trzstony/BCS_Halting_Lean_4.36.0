module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitClauses
import Mathlib.Tactic

/-! The original hidden-coin field draw followed by the exact parity
and clause-constraint mixture. The occurrence is sampled after the
constraint and does not augment either original question name. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitLaw

open Polynomial ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFieldBitDraw ProjectionPCPFieldBitClauses
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open BCSHalting RecoveryPuncturedDesign
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
  {m ℓ q s k : ℕ}

variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "Row" => Constraint (Width k : Name F m ℓ s → Type)

def clausePair : Draw F m ℓ s → Option (Row × Row)
  | .inner (.inr (j, r₀)) t w _ | .outer (.inr (j, r₀)) t w =>
    let r := innerCurve C (.inr (j, r₀)) t w
    some (productConstraint basis C read hs hRead j r₀ t r (sign j),
      zeroConstraint basis C read hs hRead j r₀ t r (sign j))
  | _ => none

theorem clausePair_same_curve (j : Job F m ℓ) (t : F) (w : Fin s → F) (u : F) :
    clausePair basis C read hs hRead sign (.inner j t w u) =
      clausePair basis C read hs hRead sign (.outer j t w) := by
  cases j <;> rfl

def equalityAverage (r : Draw F m ℓ s) (f : Row → ℝ) : ℝ :=
  𝔼 v : Point (Width k (right C r)) Bit, f (equalityConstraint basis C r v)

def sampledConstraint (r : Draw F m ℓ s) (f : Row → ℝ) : ℝ :=
  let e := equalityAverage basis C r f
  e / 2 + match clausePair basis C read hs hRead sign r with
    | none => e / 2
    | some (p, z) => (f p + f z) / 4

def constraintAverage (f : Draw F m ℓ s → Row → ℝ) : ℝ :=
  average C fun r => sampledConstraint basis C read hs hRead sign r (f r)

def occurrenceAverage (f : Draw F m ℓ s → (c : Row) → Fin c.kind.arity → ℝ) : ℝ :=
  constraintAverage basis C read hs hRead sign
    (fun r c => 𝔼 slot : Fin c.kind.arity, f r c slot)

theorem sampledConstraint_none (r : Draw F m ℓ s) (f : Row → ℝ)
    (h : clausePair basis C read hs hRead sign r = none) :
    sampledConstraint basis C read hs hRead sign r f = equalityAverage basis C r f := by
  simp only [sampledConstraint, h]
  ring

theorem sampledConstraint_some (r : Draw F m ℓ s) (f : Row → ℝ) (p z : Row)
    (h : clausePair basis C read hs hRead sign r = some (p, z)) :
    sampledConstraint basis C read hs hRead sign r f =
      equalityAverage basis C r f / 2 + f p / 4 + f z / 4 := by
  simp only [sampledConstraint, h]
  ring

theorem clausePair_position_name (r : Draw F m ℓ s) (p z : Row)
    (h : clausePair basis C read hs hRead sign r = some (p, z)) :
    (∀ i, (p.position i).1 = left C r) ∧ (∀ i, (z.position i).1 = left C r) := by
  cases r with
  | line j l t => cases h
  | inner j t w u =>
    cases j with
    | inl l => cases h
    | inr jr =>
      obtain ⟨j, r₀⟩ := jr
      cases h
      constructor <;> intro i <;> fin_cases i <;> rfl
  | outer j t w =>
    cases j with
    | inl l => cases h
    | inr jr =>
      obtain ⟨j, r₀⟩ := jr
      cases h
      constructor <;> intro i <;> fin_cases i <;> rfl

end Papers.LowTotalDegree.ProjectionPCPFieldBitLaw

