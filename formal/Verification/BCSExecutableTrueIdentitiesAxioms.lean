import Papers.LowTotalDegree.BCSHalting.ExecutableTrueIdentities

open Papers.LowTotalDegree.BCSHalting

#print axioms ExecutableFreePolynomial.same_iff
#print axioms ExecutableMatrixWord.trueWord_iff
#print axioms ExecutableTrueIdentities.mem_trueIdentities
#print axioms ExecutableTrueIdentities.boundedIdentity_true

def aTest : MatrixMachineWitness.Letter 0 :=
  MatrixMachineWitness.topLetter 0 0 1 (by decide) (MatrixMachineWitness.variableIndex .x)

#eval (ExecutableMatrixWord.trueWord 0 [],
  ExecutableMatrixWord.trueWord 0 [(aTest, false)],
  ExecutableMatrixWord.trueWord 0 [(aTest, false), (aTest, true)],
  ExecutableTrueIdentities.trueIdentities 0 0 |>.length)
