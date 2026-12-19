module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVEndpoint
public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearCommutingValue
public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearSoficBridge
import Mathlib.Tactic

/-! The same concrete pinned game has commuting value one attained,
entangled value at most 0.914, and a non-sofic solution group. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearCorollary

open RationalComparisonRows NumericWireCode NonhyperlinearWireGroup
open NonhyperlinearSVGerms NonhyperlinearSVWire
open NonhyperlinearCompilerEndpoint NonhyperlinearCommutingEndpoint
open PrecisionVerifierEndpoint PrecisionComputableVerifierEndpoint
open FixedWireLink ThreeVariableVerifierCore
open SampledComparisonGame (Answer)
open UniversalFiniteTM0 (machine)
open UniversalTM0TapeComputability (programTape)
open MatrixMachineBase MatrixMachineGap PrecisionMachineChecks
open MatrixMachineVerifier (variableOrder)
open Turing _root_.Filter
open QuantumParallelRepetition (entangledValue)

open NonhyperlinearSVEndpoint NonhyperlinearSoficBridge

/-- Representative form of a Hamming metric ultraproduct embedding. -/
def IsSofic (G : Type) [Group G] : Prop :=
  ∃ (ι : Type) (ω : Ultrafilter ι) (dim : ι → ℕ)
    (σ : G → (i : ι) → Equiv.Perm (Fin (dim i))), HammingEmbedding (ω : Filter ι) dim σ

theorem kills_mark_not_sofic (L : List RowCode) (hJ : marked L ≠ 1)
    (hKill : KillsMarked L) : ¬ IsSofic (SolutionGroup L) := by
  rintro ⟨ι, ω, dim, σ, hσ⟩
  obtain ⟨φ, hφ⟩ := exists_injective_unitary_hom (ω : Filter ι) dim σ hσ
  exact no_injective_unitary_ultraproduct L hJ hKill ι ω dim φ hφ

open ExecutableFieldTables

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1900 in
-- Preserve the exact represented verifier attached to the computable emitter.
theorem pinned_nonhyperlinear_nonsofic :
    ∃ e : Fin 8192 ≃ GaloisField 2 13, ∃ P : Certified 8192 (GaloisField 2 13) e,
      let _ := labelField P.tables e P.valid
      let _ := charTwo P.tables e P.valid
      let _ := algebra P.tables e P.valid
      let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
      ∃ (C : ℚ) (hC : 0 < C) (k : ℕ) (hk : 0 < k)
        (emit : UniversalTM0Pipeline.Program → List RowCode) (p : UniversalTM0Pipeline.Program),
        Computable emit ∧ ¬ (p.eval 0).Dom ∧ marked (emit p) ≠ 1 ∧ KillsMarked (emit p) ∧
        (emit p).map realize =
          endpointRows labelEquiv T pinnedRank k hk machine C hC (programTape p) ∧
        let u := programTape p
        let h := EJPrecisionBounds.bounds pinnedRank
        let c := checks pinnedRank k hk h machine u
        let D := layout (pinnedRank + 1) c machine u
        let g := machineGap (pinnedRank + 1) c machine u
          (machineOutput pinnedRank k hk h machine u).2
        let hg := machineGap_pos (pinnedRank + 1) c machine u
          (tolerance_pos pinnedRank k hk h machine u)
        let _ := variableOrder (pinnedRank + 1) c machine u
        let G := representedGame labelEquiv T D C g hC hg
        entangledValue G ≤ 914 / 1000 ∧
          NonhyperlinearCommutingValue.commutingValue.{0} G = 1 ∧
          ¬ IsSofic (SolutionGroup (emit p)) ∧
          ∃ S : NonhyperlinearMeasurements.Strategy
            (Equation (Variable (F := Label 8192) (repeated D C g)))
            (Variable (F := Label 8192) (repeated D C g)) Answer Bool (SolutionGroup (emit p)),
            NonhyperlinearMeasurements.winProbability G S = 1 := by
  obtain ⟨e, P, C, hC, k, hk, emit, p, he, hp, hJ, hKill, hRows, hBound, S, hPerfect⟩ :=
    pinned_nonhyperlinear_separation
  exact ⟨e, P, C, hC, k, hk, emit, p, he, hp, hJ, hKill, hRows, hBound,
    NonhyperlinearCommutingValue.commutingValue_eq_one_of_perfect _ S hPerfect,
    kills_mark_not_sofic _ hJ hKill, S, hPerfect⟩

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearCorollary
