module

public import Papers.LowTotalDegree.BCSHalting.BaseMachineGapNumericEncoding
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseMachineGapNumeric

open Turing BaseMachineCertificateDepth BaseMachineDepthExact
open HaltingCompiledGapOrdered PrimitiveGaussianCodes
open MatrixMachineWitness (machineRelators markedWord)
open PrecisionMachineChecks (checks machineOutput)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

set_option maxSynthPendingDepth 48 in
set_option synthInstance.maxSize 650 in
set_option maxHeartbeats 150000 in
-- Keep the proof of the specialized depth identity separate from the encoding algebra.
private theorem value_with_machine_depth (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (u : List Γ) (dep : ℕ)
    (hDepth :
      let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
      let W := markedWord (n + 1)
      dep = (compiledCertificates R W).depth) :
    let h := EJPrecisionBounds.bounds n
    let c := checks n k hk h M u
    let d := PrecisionSignedCompiler.signed n k hk M u
    ratValue (BaseGapRationalCode.encodeGap d.2 (dep,
      dimensions (alphabetCard (I := MatrixMachineWitness.Letter (n + 1))) d.1)) =
      MatrixMachineGap.machineGap (n + 1) c M u (machineOutput n k hk h M u).2 := by
  let h := EJPrecisionBounds.bounds n
  let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let W := markedWord (n + 1)
  let d := PrecisionSignedCompiler.signed n k hk M u
  have hLen : d.1.length = Fintype.card
      ((PrecisionMachineChecks.CheckIndex n k hk h M u ⊕ Fin 4) ⊕ Unit) :=
    (signed_metadata n k hk M u).1
  have hSum : (d.1.map List.length).sum = ∑ i, (involutory R W i).length :=
    (signed_metadata n k hk M u).2
  have hValue : ratValue d.2 = (machineOutput n k hk h M u).2 :=
    (PrecisionSignedCompiler.signed_exact n k hk M u).2
  change ratValue (BaseGapRationalCode.encodeGap d.2
    (dep, dimensions (alphabetCard (I := MatrixMachineWitness.Letter (n + 1))) d.1)) =
      computedGap R W (machineOutput n k hk h M u).2
  refine value_from_list (I := MatrixMachineWitness.Letter (n + 1))
    (K := PrecisionMachineChecks.CheckIndex n k hk (EJPrecisionBounds.bounds n) M u ⊕ Fin 4)
    (machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)
    (markedWord (n + 1)) d.1 dep d.2 (machineOutput n k hk h M u).2 hLen hSum ?_ hValue
  exact hDepth

set_option maxSynthPendingDepth 48 in
set_option synthInstance.maxSize 650 in
-- Discharge the depth equality by the audited tape-specific theorem.
theorem numericGap_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    let h := EJPrecisionBounds.bounds n
    let c := checks n k hk h M u
    ratValue (numericGap n k hk M u) =
      MatrixMachineGap.machineGap (n + 1) c M u (machineOutput n k hk h M u).2 :=
  value_with_machine_depth n k hk M u (traceDepth n k hk M u) (traceDepth_exact n k hk M u)

set_option maxSynthPendingDepth 48 in
set_option synthInstance.maxSize 650 in
theorem numericGap_pos (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    0 < ratValue (numericGap n k hk M u) := by
  rw [numericGap_exact]
  apply MatrixMachineGap.machineGap_pos
  exact PrecisionMachineChecks.tolerance_pos n k hk (EJPrecisionBounds.bounds n) M u

end Papers.LowTotalDegree.BCSHalting.BaseMachineGapNumeric
