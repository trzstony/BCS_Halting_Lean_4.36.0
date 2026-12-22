module

public import Papers.LowTotalDegree.ProjectionPCPShortUniformDecode
public import Papers.LowTotalDegree.ProjectionPCPShortRepairAverage
public import Papers.LowTotalDegree.ProjectionPCPShortLaw
import Mathlib.Tactic

/-! The actual three losses use the same raw Alice and Bob strategies.
Only the verifier, not either player, retains the hidden slot. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortStrategy

open Matrix Finset Cslib.Quantum
open BCSHalting BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortLaw
open ProjectionPCPShortOccurrence ProjectionPCPShortRepairAverage ProjectionPCPShortRepairChain
open ProjectionPCPShortUniformDecode
open scoped BigOperators ComplexOrder

variable {Name : Type} (I : Name → Type)
variable (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

structure Strategy where
  state : Matrix (ι × κ) (ι × κ) ℂ
  positive : state.PosSemidef
  normalized : state.trace = 1
  alice : AliceQuestion I → POVM (Fin 4) ι
  bob : Coordinate I → POVM Bit κ

variable {I ι κ}
variable (S : Strategy I ι κ)

def rawBob (i : Name) (r : Point (I i) Bit) : POVM Bit κ := S.bob ⟨i, r⟩

def repaired (o : Coordinate I) (t : Partner o.2) : POVM (Fin 4) ι :=
  S.alice (.repair o.1 (chosenPair o.2 t))

def constraintLoss (c : Constraint I) (k : Fin c.kind.arity) : ℝ :=
  MixedBlock.prob S.state (S.alice (.tested c)) (S.bob (c.position k))
    (fun a b => c.kind.read a k ≠ b)

theorem constraintLoss_actual (c : Constraint I) (k : Fin c.kind.arity) :
    constraintLoss S c k =
      MixedBlock.prob S.state (S.alice (.tested c)) (S.bob (c.position k))
        (fun a b => projectedBit (.tested c) (c.position k) a ≠ b) := by
  let q := AliceQuestion.tested c
  let j : Fin q.arity := k
  unfold constraintLoss
  apply congrArg (MixedBlock.prob S.state (S.alice q) (S.bob (q.position j)))
  funext a b
  exact congrArg (fun t => t ≠ b) (projectedBit_at q j a).symm

variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def uniformBranch (μ : Average Name) : ℝ :=
  μ.average (fun i => uniformLoss S.state (fun p => S.alice (.uniform i p)) (rawBob S i))

def repairBranch (μ : Average (Coordinate I)) : ℝ :=
  μ.average (fun o => totalRaw S.state o.2 (repaired S o) (rawBob S o.1)) / 3

def constraintBranch (μ : Average (Constraint I)) : ℝ :=
  μ.average (fun c => 𝔼 k : Fin c.kind.arity, constraintLoss S c k)

def shortLoss (e : Average Name) (o : Average (Coordinate I)) (c : Average (Constraint I)) : ℝ :=
  (uniformBranch S e + repairBranch S o + constraintBranch S c) / 3

end Papers.LowTotalDegree.ProjectionPCPShortStrategy
