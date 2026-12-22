module

public import Papers.LowTotalDegree.BCSHalting.MatrixMachineVerifier
public import Papers.LowTotalDegree.BCSHalting.AdjustableVerifierSerialization

/-! Exact table-driven serialization on machine inputs. A finite list of
identity words and a rational repetition gap are compiler data. No correctness
of the nonhalting gap is assumed in the executable definitions. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixMachineSerialization

open Turing MatrixMachineBase MatrixMachineVerifier MatrixMachineCodeOrder
open HaltingGroupWitness RationalComparisonRows VerifierWireFormat

variable {Γ Λ K F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
  [Fintype K] [DecidableEq K] [Encodable K]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]
  {q : ℕ}

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 512 in
/-- Serialize the fixed-weight compiler with no change to its sampling law. -/
def fixedRows (e : F ≃ Fin q) (T : TraceTable F)
    (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) (C g : ℚ) (hC : 0 < C) (hg : 0 < g) :
    List WireRow :=
  letI := variableOrder n checks M input
  ExecutableVerifierRows.serializeBase e T (layout n checks M input) C g hC hg

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 512 in
/-- The adjustable-weight variant uses the identical code order and branch
generators, with the adjusted repetition count and rational branch weights. -/
def adjustableRows (e : F ≃ Fin q) (T : TraceTable F)
    (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) (C cap g α : ℚ)
    (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g) (hα : 0 < α) (hα₁ : α < 1) :
    List WireRow :=
  letI := variableOrder n checks M input
  let D := layout n checks M input
  let d := BaseAffineData.data D
  let k := AdjustableVerifierRepetition.copyCountAt
    (MatrixMachineBase.Variable n (signedRelators n checks M input)) C cap g
  AdjustableVerifierSerialization.serialize e T (RepeatedAffineData.data d k)
    (BaseToRevisedVerifier.repeatedWidth D)
    (AdjustableVerifierRepetition.copyCountAt_pos C cap g hC hcap hg) α hα hα₁

end Papers.LowTotalDegree.BCSHalting.MatrixMachineSerialization
