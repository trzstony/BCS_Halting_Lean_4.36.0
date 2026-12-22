module

public import Papers.LowTotalDegree.BCSHalting.MachineNumericWireGap
public import Papers.LowTotalDegree.BCSHalting.NumericRepetitionCount

/-! The fixed wire serializer executed at the verified numeric copy count. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MachineNumericCopies

open Turing RationalComparisonRows VerifierWireFormat PrimitiveGaussianCodes
open MatrixMachineSerialization MatrixMachineVerifier NumericRepetitionCount
open MatrixMachineConditionalVerifier PrecisionMachineChecks
open HaltingGroupWitness (Word)

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]

section Generic

variable {K : Type} [Fintype K] [DecidableEq K] [Encodable K]

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1050 in
def atCopies {q : ℕ} (e : F ≃ Fin q) (T : TraceTable F)
    (n : ℕ) (c : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (u : List Γ) (r : ℕ) (hr : 0 < r) : List WireRow :=
  letI := variableOrder n c M u
  let D := MatrixMachineBase.layout n c M u
  ExecutableVerifierRows.serialize e T (RepeatedAffineData.data (BaseAffineData.data D) r)
    (BaseToRevisedVerifier.repeatedWidth D) hr

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1050 in
theorem atCopies_eq {q : ℕ} (e : F ≃ Fin q) (T : TraceTable F)
    (n : ℕ) (c : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (u : List Γ) (C g : ℚ) (hC : 0 < C) (hg : 0 < g)
    (r : ℕ) (hr : 0 < r)
    (h : r = BaseToRevisedVerifier.copyCount
      (MatrixMachineBase.Variable n (MatrixMachineBase.signedRelators n c M u)) C g) :
    atCopies e T n c M u r hr = fixedRows e T n c M u C g hC hg := by
  subst r
  rfl

end Generic

set_option maxSynthPendingDepth 45 in
theorem copies_pos (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ)
    (hC : 0 < ratValue C) : 0 < copies n k hk M C u := by
  rw [copies_exact n k hk M C u hC]
  exact BaseToRevisedVerifier.copyCount_pos _ _ hC (BaseMachineGapNumeric.numericGap_pos n k hk M u)

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1050 in
/-- The serializer takes the exact computable integer schedule directly. -/
def rows {q : ℕ} (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (u : List Γ) (C : RatCode) (hC : 0 < ratValue C) : List WireRow :=
  atCopies e T (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    (copies n k hk M C u) (copies_pos n k hk M C u hC)

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1050 in
/-- Neither the integer schedule nor its use changes a single serialized row. -/
theorem rows_eq {q : ℕ} (e : F ≃ Fin q) (T : TraceTable F)
    (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) (C : RatCode)
    (hC : 0 < ratValue C) :
    rows e T n k hk M u C hC =
      machineRows e T (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
        (ratValue C) (machineOutput n k hk (EJPrecisionBounds.bounds n) M u).2 hC
        (tolerance_pos n k hk (EJPrecisionBounds.bounds n) M u) := by
  apply Eq.trans _ (MachineNumericWireGap.rows_eq e T n k hk M u (ratValue C) hC)
  unfold rows MachineNumericWireGap.rows
  exact atCopies_eq e T (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u)
    M u (ratValue C) _ hC _ _ _ (copies_exact n k hk M C u hC)

end Papers.LowTotalDegree.BCSHalting.MachineNumericCopies
