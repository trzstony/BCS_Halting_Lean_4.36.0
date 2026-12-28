import NativeRevisionConsequencesTraceNegative
import NativeRevisionQuadraticCore

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HaltingLCS.NativeRevisionConsequencesActualTraceNegative
open Classical Matrix QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting
open NativeRevisionQuadraticCompiler NativeRevisionCompilerAssembly
open NativeRevisionQuadraticFinal NativeQuadraticAnalytic
open NativeActualRootPackets (RawInput)
open NativeHaltingLCSSpecification (halts Decoded)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open NativeRevisionConsequencesTraceNegative
open ExplicitCompiler (Name)
open scoped Matrix.Norms.L2Operator

theorem actual_quadratic_trilinear_negative (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∀ p : RawInput, ¬ halts p →
      let out := Decoded (fixedCompiler k p)
      (∀ row ∈ fixedCompiler k p, NativeFinalListGame.ValidEncodedRow row) ∧
      ∃ N : Nonempty (Fin out.length), let _ := N
      entangledValue (NativeFinalListGame.game out) ≤ (9134/10000 : ℝ) ∧
      ∀ {N : Type} [Fintype N] [Nonempty N] (O : Name → Matrix N N ℂ),
        (∀ v, ‖O v‖ ≤ 1) →
        ‖(traceListAverage out O).trace / (Fintype.card N : ℂ)‖ ≤ ε := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_quadratic_separation
    (show 10^(12 : ℕ) ≤ manuscriptRank from le_rfl)
  obtain ⟨k₀,hk₀,H⟩ := all_large_trace_negative δ ε hδ hε
  refine ⟨k₀,hk₀,?_⟩
  intro k hk p hp
  let eq := Fintype.equivFin BinaryPairedPrefix.States
  let es := Fintype.equivFin BinaryUniversalPrefix.Tape
  let w := toWitness (NativeQuadraticEndToEndEvidence.evidence eq es p) δ hSep
  let _ := w.alphabetDecidable
  let _ := w.occurrenceDecidable
  let _ := w.alphabetFinite
  let _ := w.occurrenceFinite
  exact H k hk w.rels w.marker w.weight w.positiveWeight
    w.totalWeight w.shortRelators w.shortMarker 10 (signedOutput eq es p)
    w.inputLength w.markerLength w.massValid w.fidelity (w.sound hp)
end HaltingLCS.NativeRevisionConsequencesActualTraceNegative
#print axioms HaltingLCS.NativeRevisionConsequencesActualTraceNegative.actual_quadratic_trilinear_negative
