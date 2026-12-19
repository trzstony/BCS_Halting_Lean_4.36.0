import Papers.LowTotalDegree.BCSHalting.MatrixMachineVerifier

open Papers.LowTotalDegree.BCSHalting

#print axioms MatrixGroupWords.transvection_comm
#print axioms MatrixGroupWords.value_expressionWord
#print axioms MatrixMachineWitness.value_killWord
#print axioms MatrixMachineWitness.value_centralWord
#print axioms MatrixMachineWitness.halts_finite_matrix_witness
#print axioms MatrixMachineBase.halts_has_operatorSolution
#print axioms MatrixMachineBase.halts_base_perfect
#print axioms MatrixMachineVerifier.halts_fixed_perfect
#print axioms MatrixMachineVerifier.halts_adjustable_perfect

#eval ((MatrixMachineWitness.killWord 0 (.mul .one .one)).length,
  (MatrixMachineWitness.markedWord 0).length)
