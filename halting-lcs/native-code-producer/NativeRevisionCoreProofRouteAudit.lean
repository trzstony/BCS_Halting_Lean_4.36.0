import NativeRevisionQuadraticCore
import NativeProofRouteAuditCore

/-! Audit actual core kernel constant dependencies; inherited generic
library imports must not substitute the old degree-eight main theorem. -/
open HaltingLCS.ProofRouteAudit
set_option maxHeartbeats 0

run_cmd do
  audit `HaltingLCS.NativeRevisionQuadraticFinal.theorem_1_revised
    [ `HaltingLCS.NativeRevisionQuadraticCompiler.correct_from_actual_evidence,
      `HaltingLCS.NativeQuadraticEndToEndEvidence.evidence,
      `HaltingLCS.NativeQuadraticJoinedCompiler.outputData_polytime,
      `HaltingLCS.NativeQuadraticAnalytic.uniform_quadratic_separation,
      `HaltingLCS.QuadraticSelected.rounded_quadratic_periodic,
      `HaltingLCS.NativeQuadratic.finite_model,
      `HaltingLCS.NativeRevisionGenericBackend.all_large_backend,
      `QuantumParallelRepetition.distributionUniformExponential ]
    [ `HaltingLCS.NativeHaltingLCSSpecification.theorem_1_1,
      `HaltingLCS.NativeActualAllRootEvidence.runtimeEvidence,
      `HaltingGameValue.HaltingReducesToGameValue ]

#print axioms HaltingLCS.NativeRevisionQuadraticFinal.theorem_1_revised
