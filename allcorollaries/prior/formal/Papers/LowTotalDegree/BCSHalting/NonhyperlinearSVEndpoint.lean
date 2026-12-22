module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVWire
public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearCommutingEndpoint
import Mathlib.Tactic

/-! The exact pinned solution group has a nontrivial marked involution
killed by every homomorphism to a metric ultraproduct of finite unitary
groups. The same verifier has the certified entangled gap and attained
perfect commuting strategy. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVEndpoint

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

def KillsMarked (L : List RowCode) : Prop :=
  ∀ (ι : Type) (ω : Filter ι) (dim : ι → ℕ) (φ : SolutionGroup L →* UQ ω dim),
    φ (marked L) = 1

theorem no_injective_unitary_ultraproduct (L : List RowCode) (hJ : marked L ≠ 1)
    (hk : KillsMarked L) (ι : Type) (ω : Ultrafilter ι) (dim : ι → ℕ)
    (φ : SolutionGroup L →* UQ (ω : Filter ι) dim) : ¬ Function.Injective φ := by
  intro hi
  apply hJ
  apply hi
  rw [map_one]
  exact hk ι ω dim φ

variable {F X V : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
  [Encodable X] [Encodable V] {q : ℕ}

set_option synthInstance.maxSize 1300 in
-- Reuse the exact typed wire law and predicate, including the unchanged masses.
theorem killsMarked_of_exact_gap (e : F ≃ Fin q) (T : TraceTable F) (D : BaseGame.Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) (yes : Prop)
    (H : ExactVerifier e T D C g hC hg yes) (hNo : ¬ yes)
    (L : List RowCode) (hL : L.map realize = rows e T D C g hC hg) : KillsMarked L := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  intro ι ω dim φ
  by_contra hJ
  have hVal := value_one_if_separates ω dim L φ (representedGame e T D C g hC hg)
    (fun r v => by rw [hL]; exact H.2.1 r v) (fun _ _ _ _ => rfl) hJ
  have hn := H.2.2.2.1 hNo
  rw [hVal] at hn
  norm_num at hn

open ExecutableFieldTables

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1900 in
-- All properties come from the same pinned compiler input and rows.
theorem pinned_nonhyperlinear_separation :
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
          ∃ S : NonhyperlinearMeasurements.Strategy
            (Equation (Variable (F := Label 8192) (repeated D C g)))
            (Variable (F := Label 8192) (repeated D C g)) Answer Bool (SolutionGroup (emit p)),
            NonhyperlinearMeasurements.winProbability G S = 1 := by
  obtain ⟨e, P, hP⟩ := pinned_self_code
  let := labelField P.tables e P.valid
  let := charTwo P.tables e P.valid
  let := algebra P.tables e P.valid
  let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
  obtain ⟨C, hC, k, hk, emit, he, H, hEq, p, hp, hJ⟩ := hP
  let u := programTape p
  let h := EJPrecisionBounds.bounds pinnedRank
  let c := checks pinnedRank k hk h machine u
  let D := layout (pinnedRank + 1) c machine u
  let g := machineGap (pinnedRank + 1) c machine u (machineOutput pinnedRank k hk h machine u).2
  let hg := machineGap_pos (pinnedRank + 1) c machine u
    (tolerance_pos pinnedRank k hk h machine u)
  let := variableOrder (pinnedRank + 1) c machine u
  have hSpec : ExactVerifier labelEquiv T D C g hC hg ((TM0.eval machine u).Dom) := H.1 u
  have hL : (emit p).map realize = rows labelEquiv T D C g hC hg :=
    (hEq p).trans (endpointRows_eq labelEquiv T pinnedRank k hk machine C hC u)
  have hNo : ¬ (TM0.eval machine u).Dom := fun hDom =>
    hp ((UniversalFiniteTM0.machine_dom p).mp hDom)
  refine ⟨e, P, C, hC, k, hk, emit, p, he, hp, hJ, ?_, hEq p, ?_, ?_⟩
  · exact killsMarked_of_exact_gap labelEquiv T D C g hC hg _ hSpec hNo (emit p) hL
  · exact hSpec.2.2.2.1 hNo
  · exact perfect_of_exact_rows labelEquiv T D C g hC hg _ hSpec (emit p) hL hJ

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVEndpoint
