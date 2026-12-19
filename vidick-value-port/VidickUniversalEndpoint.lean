module

public import VidickSerializedValue
public import VidickTaggedComputability
public import Papers.LowTotalDegree.BCSHalting.UniversalTaggedWireInput
import Mathlib.Tactic

/-! The verified integer game data and lower semidecider are attached
to the exact same universal-machine verifier and its original cutoff. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.VidickUniversalEndpoint

open QuantumParallelRepetition
open RationalComparisonRows PrecisionVerifierEndpoint UniversalComputableVerifierEndpoint
open PrecisionUniformFromRankModel PrecisionComputableVerifierEndpoint
open UniversalTaggedWireInput
open UniversalTM0Pipeline (Program)
open UniversalTM0TapeComputability (programTape)
open UniversalFiniteTM0 (machine)
open MatrixMachineBase MatrixMachineVerifier MatrixMachineGap PrecisionMachineChecks
open BaseToRevisedVerifier
open HaltingGameValue (GameData)
open NumericWireCode
open PrimitiveGaussianCodes
open TaggedRawVerifierWeights (EncodedRow decode)
open Turing

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

section Verdicts

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
  [Encodable X] [Encodable V]

set_option maxSynthPendingDepth 38 in
set_option synthInstance.maxSize 1500 in
set_option maxHeartbeats 700000 in
-- Elaborate the repeated game while its finite base alphabets are abstract.
theorem raw_verdicts (e : F ≃ Fin q) (T : TraceTable F) (D : BaseGame.Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) (yes : Prop)
    (S₀ : ExactVerifier e T D C g hC hg yes) (L : List EncodedRow)
    (hL : L.map decode = PrecisionVerifierEndpoint.rows e T D C g hC hg)
    (hN : ∀ r ∈ L, r.2.2.1 ≤ r.2.1) :
    (yes → MIPRE.quantumValue (VidickTaggedData.data L).game = 1) ∧
      (¬ yes → MIPRE.quantumValue (VidickTaggedData.data L).game ≤ 914 / 1000) := by
  classical
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let R := FixedWireLink.repeated D C g
  let : Nonempty (ThreeVariableVerifierCore.Variable (F := F) R) :=
    ⟨ThreeVariableVerifierCore.left R (fun _ => Classical.choice inferInstance)
      0 0 ⟨1, one_ne_zero⟩⟩
  let Q := SerializedRevisedVerifier.code e T R (repeatedWidth D) (copyCount_pos C g hC hg)
  have hRows : L.map decode = PositiveVerifierWire.support (VerifierWireFormat.serialize Q) := hL
  have hValue : MIPRE.quantumValue (VidickTaggedData.data L).game =
      entangledValue (FixedWireLink.representedGame e T D C g hC hg) :=
    VidickSerializedValue.value_eq Q L hRows hN
  refine ⟨?_, ?_⟩
  · intro hy
    obtain ⟨S, hS⟩ := S₀.2.2.1 hy
    rw [hValue]
    have hLower := le_csSup (winProbabilities_bddAbove (FixedWireLink.representedGame e T D C g hC hg))
      (show S.winProbability ∈ Set.range Strategy.winProbability from ⟨S, rfl⟩)
    exact le_antisymm (entangledValue_le_one _) (hS ▸ hLower)
  · intro hn
    rw [hValue]
    exact S₀.2.2.2.1 hn

end Verdicts

set_option maxSynthPendingDepth 38 in
set_option synthInstance.maxSize 1500 in
set_option maxHeartbeats 1300000 in
-- Elaborate the universal tape's dependent base and repeated question alphabets.
theorem exact_description (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (C : ℚ) (hC : 0 < C) (H : UniversalOutputSpec e T n k hk C hC) :
    ∃ G : Program → GameData, Computable G ∧ ∀ p : Program,
      ((p.eval 0).Dom → MIPRE.quantumValue (G p).game = 1) ∧
      (¬ (p.eval 0).Dom → MIPRE.quantumValue (G p).game ≤ 914 / 1000) := by
  classical
  obtain ⟨emit, hEmit, hExact⟩ := computable_tagged_input e T n k hk C hC H
  refine ⟨fun p => VidickTaggedData.data (emit p),
    VidickTaggedComputability.data_computable.comp hEmit, ?_⟩
  intro p
  let u := programTape p
  let h := EJPrecisionBounds.bounds n
  let c := checks n k hk h machine u
  let D := layout (n + 1) c machine u
  let g := machineGap (n + 1) c machine u (machineOutput n k hk h machine u).2
  let hg := machineGap_pos (n + 1) c machine u (tolerance_pos n k hk h machine u)
  let := variableOrder (n + 1) c machine u
  obtain ⟨hRows, hNum, hDom⟩ := hExact p
  have hSpec : ExactVerifier e T D C g hC hg ((TM0.eval machine u).Dom) := H.1 u
  have hv := raw_verdicts e T D C g hC hg _ hSpec (emit p) hRows hNum
  exact ⟨fun hy => hv.1 (hDom.mpr hy), fun hn => hv.2 (fun hy => hn (hDom.mp hy))⟩

theorem exists_exact_semidecider (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (C : ℚ) (hC : 0 < C) (H : UniversalOutputSpec e T n k hk C hC) :
    ∃ G : Program → GameData, Computable G ∧
      REPred (fun p => (19 : ℝ) / 20 < MIPRE.quantumValue (G p).game) ∧
      ∀ p : Program, ((19 : ℝ) / 20 < MIPRE.quantumValue (G p).game) ↔ (p.eval 0).Dom := by
  obtain ⟨G, hG, hCases⟩ := exact_description e T n k hk C hC H
  refine ⟨G, hG, VidickTaggedData.semidecides_of_exact_description G hG _ (fun _ => rfl), ?_⟩
  intro p
  constructor
  · intro hv
    by_contra hn
    linarith only [hv, (hCases p).2 hn]
  · intro hp
    rw [(hCases p).1 hp]
    norm_num

open ExecutableFieldTables

theorem exists_pinned_semidecider_of_reconstruction
    (hRec : AmbientReconstruction pinnedRank (EJPrecisionBounds.bounds pinnedRank) machine) :
    ∃ G : Program → GameData, Computable G ∧
      REPred (fun p => (19 : ℝ) / 20 < MIPRE.quantumValue (G p).game) ∧
      ∀ p : Program, ((19 : ℝ) / 20 < MIPRE.quantumValue (G p).game) ↔ (p.eval 0).Dom := by
  obtain ⟨e, P, hp⟩ := exists_pinned_universal_output_of_reconstruction hRec
  let := labelField P.tables e P.valid
  let := charTwo P.tables e P.valid
  let := algebra P.tables e P.valid
  let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
  obtain ⟨C, hC, _, k, hk, H⟩ := hp
  exact exists_exact_semidecider labelEquiv T pinnedRank k hk C hC H

end Papers.LowTotalDegree.BCSHalting.VidickUniversalEndpoint
