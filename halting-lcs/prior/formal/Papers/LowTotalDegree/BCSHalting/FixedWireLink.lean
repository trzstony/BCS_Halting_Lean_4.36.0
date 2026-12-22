module

public import Papers.LowTotalDegree.BCSHalting.MatrixMachineConditionalVerifier
import Mathlib.Tactic

/-! The fixed wire-table compiler emits three distinct numeric slots
with normalized rational mass, and the represented game has exactly
the mathematical verifier's value and attained completeness. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.FixedWireLink

open BaseGame ExecutableVerifierRows BaseToRevisedVerifier QuantumParallelRepetition
open ThreeVariableVerifierCore RationalComparisonRows VerifierWireFormat

variable {F X V : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
  [Encodable X] [Encodable V] {q : ℕ}

abbrev repeated (D : Layout X V) (C g : ℚ) :=
  RepeatedAffineData.data (BaseAffineData.data D) (copyCount V C g)

set_option synthInstance.maxSize 512 in
abbrev representedGame (e : F ≃ Fin q) (T : TraceTable F) (D : Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) :=
  ThreeVariableVerifierCore.game (SerializedRevisedVerifier.rational e T (repeated D C g)
    (repeatedWidth D) (copyCount_pos C g hC hg))

set_option synthInstance.maxSize 512 in
theorem distinct_mass (e : F ≃ Fin q) (T : TraceTable F) (D : Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) :
    let L := serializeBase e T D C g hC hg
    (∀ r ∈ L, Function.Injective r.atSlot ∧ 0 ≤ r.mass) ∧ (L.map WireRow.mass).sum = 1 := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let A := SerializedRevisedVerifier.code e T (repeated D C g)
    (repeatedWidth D) (copyCount_pos C g hC hg)
  change (∀ r ∈ VerifierWireFormat.serialize A, _) ∧ _
  constructor
  · intro r hr
    obtain ⟨j, rfl⟩ := (mem_serialize A r).mp hr
    exact ⟨encodeRow_distinct A j, A.nonneg j⟩
  · change (((Encodable.sortedUniv _).map (encodeRow A)).map WireRow.mass).sum = 1
    rw [List.map_map, sum_sortedUniv]
    exact A.normalized

set_option synthInstance.maxSize 512 in
theorem wireWeights (e : F ≃ Fin q) (T : TraceTable F) (D : Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g)
    (r : Equation (Variable (F := F) (repeated D C g)))
    (v : Variable (F := F) (repeated D C g)) :
    let _ : Encodable F := Encodable.ofEquiv (Fin q) e
    (wireWeight (serializeBase e T D C g hC hg) (encodeEquation r) (Encodable.encode v) : ℝ) =
      (representedGame e T D C g hC hg).questionWeight r v :=
  wireWeight_eq e T _ _ _ r v

set_option synthInstance.maxSize 512 in
omit [Encodable X] [Encodable V] in
theorem value_eq (e : F ≃ Fin q) (T : TraceTable F) (D : Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) :
    entangledValue (representedGame e T D C g hC hg) =
      entangledValue (output (F := F) D C g hC hg) :=
  SerializedRevisedVerifier.value_eq e T _ _ _

set_option synthInstance.maxSize 512 in
omit [Encodable X] [Encodable V] in
theorem perfect_iff (e : F ≃ Fin q) (T : TraceTable F) (D : Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) :
    (∃ S : Strategy (representedGame e T D C g hC hg), S.winProbability = 1) ↔
      MatrixMachineVerifier.FixedPerfect (F := F) D C g hC hg :=
  SerializedRevisedVerifier.exists_perfect_iff e T _ _ _

end Papers.LowTotalDegree.BCSHalting.FixedWireLink
