import Papers.LowTotalDegree.BCSHalting.ExecutableVerifierRows

#print axioms Papers.LowTotalDegree.BCSHalting.RationalComparisonRows.exists_trace_list
#print axioms Papers.LowTotalDegree.BCSHalting.RationalComparisonRows.game_eq
#print axioms Papers.LowTotalDegree.BCSHalting.VerifierLineChange.address_map
#print axioms Papers.LowTotalDegree.BCSHalting.SerializedRevisedVerifier.renamed_game_eq
#print axioms Papers.LowTotalDegree.BCSHalting.SerializedRevisedVerifier.exists_perfect_iff
#print axioms Papers.LowTotalDegree.BCSHalting.SerializedRevisedVerifier.value_eq
#print axioms Papers.LowTotalDegree.BCSHalting.VerifierWireFormat.wireWeight_eq
#print axioms Papers.LowTotalDegree.BCSHalting.ExecutableVerifierRows.wireWeight_eq

namespace Papers.LowTotalDegree.BCSHalting.Verification.ExecutableVerifier

def tiny : AffineGameReuse.Data Unit Unit 1 where
  width _ := 0
  weight _ _ := 1
  nonnegative _ _ := by norm_num
  normalized := by simp
  linear _ _ _ _ := 0
  offset _ _ _ := 0

def twoTrace : RationalComparisonRows.TraceTable (ZMod 2) where
  bit z := decide (z ≠ 0)
  correct z := by rw [Algebra.trace_self_apply]

set_option synthInstance.maxSize 512 in
def tinyRows : List VerifierWireFormat.WireRow :=
  ExecutableVerifierRows.serialize (ZMod.finEquiv 2).toEquiv.symm twoTrace tiny
    (b := 0) (fun _ => Nat.le_refl _) (by decide)

/- The example is only a runnable serialization smoke test, not the
field-size choice needed by the same-state decoder. -/
#eval (tinyRows.length, (tinyRows.map (·.mass)).sum,
  tinyRows.all (fun r => r.v₀ != r.v₁ && r.v₀ != r.v₂ && r.v₁ != r.v₂))

end Papers.LowTotalDegree.BCSHalting.Verification.ExecutableVerifier
