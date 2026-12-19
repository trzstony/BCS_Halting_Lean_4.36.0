module

public import Papers.LowTotalDegree.ProjectionPCPShortDecodedBudget
public import Papers.LowTotalDegree.ProjectionPCPFieldBitCorrectness
public import Papers.LowTotalDegree.ProjectionPCPFieldRecovery
import Mathlib.Tactic

/-! Postprocess the decoded words as coefficients and field values on
the original state, and retain the actual original hidden draw. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortFieldRecovery

open Matrix Cslib.Quantum StrategyMatrix
open BCSHalting BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortDecodedBudget
open ProjectionPCPShortWordReadout
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitCorrectness
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)

set_option autoImplicit false

variable (S : ProjectionPCPShortStrategy.Strategy (Width k : Name F m ℓ s → Type) ι κ)
    (D : Decoded S)

def recoveredAlice (a : ProjectionPCPFieldSampler.AliceQuestion F m ℓ s) :
    POVM (Answer F s) ι :=
  let f (w : Point (Width k (Sum.inl a : Name F m ℓ s)) Bit → Bit) :=
    aliceAnswer basis a (ProjectionPCPShortWordReadout.read w)
  mapOutcome f (D.P (Sum.inl a : Name F m ℓ s))

def recoveredBob (b : ProjectionPCPFieldSampler.BobQuestion F m ℓ s) : POVM F κ :=
  let f (w : Point (Width k (Sum.inr b : Name F m ℓ s)) Bit → Bit) :=
    bobAnswer basis b (ProjectionPCPShortWordReadout.read w)
  mapOutcome f (D.Q (Sum.inr b : Name F m ℓ s))

def recovered : ProjectionPCPFirstLineDecode.Strategy F m ℓ s ι κ where
  state := S.state
  positive := S.positive
  normalized := S.normalized
  alice := recoveredAlice basis S D
  bob := recoveredBob basis S D

def accept (read : F → Bool) (sign : Fin ℓ → Fin 3 → Bool) :
    Draw F m ℓ s → Answer F s → F → Bool
  | .line _ _ t => fun a b => lineAccept a t b
  | .inner j _ _ u => fun a b => innerAccept C read sign j a u b
  | .outer j _ _ => fun a b => outerAccept C read sign j a b

def decodedAccept (read : F → Bool) (sign : Fin ℓ → Fin 3 → Bool) (r : Draw F m ℓ s)
    (a : Point (Width k (left C r)) Bit → Bit)
    (b : Point (Width k (right C r)) Bit → Bit) : Bool :=
  accept C read sign r (aliceAnswer basis (questions C r).1 (ProjectionPCPShortWordReadout.read a))
    (bobAnswer basis (questions C r).2 (ProjectionPCPShortWordReadout.read b))

end Papers.LowTotalDegree.ProjectionPCPShortFieldRecovery
