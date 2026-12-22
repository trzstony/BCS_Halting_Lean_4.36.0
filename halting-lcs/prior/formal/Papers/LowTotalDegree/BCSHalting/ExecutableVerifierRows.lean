module

public import Papers.LowTotalDegree.BCSHalting.SerializedRevisedVerifier
public import Papers.LowTotalDegree.BCSHalting.VerifierWireFormat
public import Papers.LowTotalDegree.BCSHalting.BaseToRevisedVerifier

/-! Compile the exact named-row verifier to an executable list of rational
wire rows, once the fixed field has numeric labels and a trace column. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ExecutableVerifierRows

open ThreeVariableVerifierCore RationalComparisonRows VerifierWireFormat
open QuantumParallelRepetition

variable {F X Y V : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] [Encodable X] [Encodable Y] {q b k : ℕ}

set_option synthInstance.maxSize 512 in
def serialize (e : F ≃ Fin q) (T : TraceTable F) (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) : List WireRow :=
  letI : Encodable F := Encodable.ofEquiv (Fin q) e
  VerifierWireFormat.serialize (SerializedRevisedVerifier.code e T D hb hk)

set_option synthInstance.maxSize 512 in
theorem wireWeight_eq (e : F ≃ Fin q) (T : TraceTable F) (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) (r : Equation (Variable (F := F) D))
    (v : Variable (F := F) D) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    (wireWeight (serialize e T D hb hk) (encodeEquation r) (Encodable.encode v) : ℝ) =
      (game (SerializedRevisedVerifier.rational e T D hb hk)).questionWeight r v := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let : DecidableEq (Variable (F := F) D) := Encodable.decidableEqOfEncodable _
  exact (congrArg (fun z : ℚ => (z : ℝ))
    (VerifierWireFormat.wireWeight_eq (SerializedRevisedVerifier.code e T D hb hk) r v)).trans
      (RationalVerifierCode.pairWeight_eq (SerializedRevisedVerifier.code e T D hb hk) r v).symm

variable [Fintype V] [LinearOrder V] [Nonempty X] [Encodable V]

open BaseToRevisedVerifier

set_option synthInstance.maxSize 512 in
/-- The executable Section 9 compiler on an already constructed base LCS
instance and rational input-specific gap. This excludes the earlier
machine-to-base compiler and its gap verification. -/
def serializeBase (e : F ≃ Fin q) (T : TraceTable F) (D : BaseGame.Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) : List WireRow :=
  serialize e T (RepeatedAffineData.data (BaseAffineData.data D) (copyCount V C g))
    (repeatedWidth D) (copyCount_pos C g hC hg)

end Papers.LowTotalDegree.BCSHalting.ExecutableVerifierRows
