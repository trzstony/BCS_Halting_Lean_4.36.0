module

public import Papers.LowTotalDegree.BCSHalting.BaseMachineGapNumeric
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineConditionalVerifier

/-! The actual fixed serializer takes the verified numeric gap from the tape.
Its row list is unchanged, including order, parity bits and exact masses. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MachineNumericWireGap

open Turing BaseMachineGapNumeric PrimitiveGaussianCodes
open RationalComparisonRows VerifierWireFormat MatrixMachineSerialization
open MatrixMachineConditionalVerifier PrecisionMachineChecks
open HaltingGroupWitness (Word)

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1050 in
/-- Fixed serializer with the tape's verified numeric rational gap. -/
def rows {q : ℕ} (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (u : List Γ) (C : ℚ) (hC : 0 < C) : List WireRow :=
  fixedRows e T (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    C (ratValue (numericGap n k hk M u)) hC (numericGap_pos n k hk M u)

section GapCongr

variable {K : Type} [Fintype K] [DecidableEq K] [Encodable K]

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1050 in
private theorem fixedRows_congr {q : ℕ} (e : F ≃ Fin q) (T : TraceTable F)
    (n : ℕ) (c : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (u : List Γ) (C g g' : ℚ)
    (hC : 0 < C) (hg : 0 < g) (hg' : 0 < g') (hgg' : g = g') :
    fixedRows e T n c M u C g hC hg = fixedRows e T n c M u C g' hC hg' := by
  subst g'
  rfl

end GapCongr

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1050 in
/-- The literal machine compiler output agrees with the numeric-gap path. -/
theorem rows_eq {q : ℕ} (e : F ≃ Fin q) (T : TraceTable F)
    (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) (C : ℚ)
    (hC : 0 < C) :
    rows e T n k hk M u C hC =
      machineRows e T (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
        C (machineOutput n k hk (EJPrecisionBounds.bounds n) M u).2 hC
        (tolerance_pos n k hk (EJPrecisionBounds.bounds n) M u) := by
  unfold rows machineRows
  exact fixedRows_congr e T (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u)
    M u C _ _ hC _ _ (numericGap_exact n k hk M u)

end Papers.LowTotalDegree.BCSHalting.MachineNumericWireGap
