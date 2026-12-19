import Papers.LowTotalDegree.BCSHalting.ExecutableFieldTables

#print axioms Papers.LowTotalDegree.BCSHalting.ExecutableFieldTables.field
#print axioms Papers.LowTotalDegree.BCSHalting.ExecutableFieldTables.labelField
#print axioms Papers.LowTotalDegree.BCSHalting.ExecutableFieldTables.exists_pinned_tables
#print axioms Papers.LowTotalDegree.BCSHalting.ExecutableFieldTables.serializeBase

namespace Papers.LowTotalDegree.BCSHalting.Verification.ExecutableFieldTables

open Papers.LowTotalDegree.BCSHalting.ExecutableFieldTables

def binaryLabels : Fin 2 ≃ ZMod 2 := (ZMod.finEquiv 2).toEquiv

def computed : List ℕ := by
  letI := labelField (make binaryLabels) binaryLabels (valid_make binaryLabels)
  let a : Label 2 := ⟨0⟩
  let b : Label 2 := ⟨1⟩
  exact [(a+b).val.val, (b+b).val.val, ((b : Label 2)⁻¹).val.val]

#eval computed

end Papers.LowTotalDegree.BCSHalting.Verification.ExecutableFieldTables
