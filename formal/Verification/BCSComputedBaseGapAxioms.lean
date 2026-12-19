import Papers.LowTotalDegree.BCSHalting.HaltingCompiledGapOrdered

open Papers.LowTotalDegree.BCSHalting
open HaltingCompiledGapOrdered

/-- Compilation of this ordinary definition checks that the complete
rational gap routine has executable code. -/
def executableBaseGap {I K : Type} [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K] [Encodable I] [Encodable K]
    (R : K → FreeGroup I) (W : FreeGroup I) (d : ℚ) : ℚ :=
  computedGap R W d

#print axioms executableBaseGap
#print axioms BaseRowOrder.compiledOrder
#print axioms compiledDeductions
#print axioms compiledCertificates
#print axioms computedGap_pos
#print axioms computedGap_le_one
#print axioms value_le_one_sub_computedGap
