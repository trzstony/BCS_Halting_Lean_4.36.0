import Papers.LowTotalDegree.TupleNativeMIPRELogBudget

set_option linter.hashCommand false

open MIPRE.TM.CookLevin.Desc MIPRE.TM.CookLevin.Pad Papers.LowTotalDegree.Tuple

#print axioms logValid_of_valid
#print axioms logValid_powerOfTwo_example
#print axioms not_valid_powerOfTwo_example
#print axioms LogValid.bitIndex_le
#print axioms LogValid.natIndex_le_run
#print axioms LogValid.natIndex_le_tape
#print axioms runBound_le_relaxed
#print axioms runBound_le_two_pow_relaxed
#print axioms fixedLen_of_logValid
#print axioms describe_describes_logValid
#print axioms describe_size_le_logValid
#print axioms nativeMIPREPaddedValidClauseProgram_logValid
#print axioms nativeMIPREPaddedCircuitSpec_logValid
#print axioms nativeMIPREPaddedAnswerCircuit_logValid
#print axioms nativeMIPREPaddedProtocol_instantiates_logValid
#print axioms nativeMIPREPaddedPacket_size_manuscript
