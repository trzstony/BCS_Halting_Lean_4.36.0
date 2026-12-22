module

public import Papers.LowTotalDegree.BCSHalting.PositiveVerifierWire
public import Papers.LowTotalDegree.BCSHalting.BaseRepeatedProjectiveRecovery
public import Papers.LowTotalDegree.BCSHalting.EJPrecisionVerifier
public import Papers.LowTotalDegree.BCSHalting.ExecutableFieldTables
public import Papers.LowTotalDegree.BCSHalting.PrecisionUniformFromRankModel
import Mathlib.Tactic

/-! The concrete fixed-weight verifier's endpoint. The only gap premise
is the original word-level uniform cutoff (or the ambient reconstruction
which supplies it), prior to constructing either game. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionVerifierEndpoint

open Turing
open QuantumParallelRepetition ThreeVariableVerifierCore VerifierWireFormat RationalComparisonRows
open FixedWireLink BaseToRevisedVerifier
open MatrixMachineBase MatrixMachineVerifier MatrixMachineGap MatrixMachineConditionalVerifier
open PrecisionMachineChecks PrecisionFixedVerifier PrecisionUniformFromRankModel

section GameEndpoint

variable {F X V : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
  [Encodable X] [Encodable V] {q : ℕ}

set_option synthInstance.maxSize 980 in
abbrev rows (e : F ≃ Fin q) (T : TraceTable F) (D : BaseGame.Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) : List WireRow :=
  PositiveVerifierWire.support (ExecutableVerifierRows.serializeBase e T D C g hC hg)

set_option synthInstance.maxSize 980 in
def ExactVerifier (e : F ≃ Fin q) (T : TraceTable F) (D : BaseGame.Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) (yes : Prop) : Prop :=
  let L := rows e T D C g hC hg
  let G := representedGame e T D C g hC hg
  let RB := (BaseGame.game D).repeat (copyCount V C g)
  ((∀ r ∈ L, Function.Injective r.atSlot ∧ 0 < r.mass) ∧ (L.map WireRow.mass).sum = 1) ∧
  (let _ : Encodable F := Encodable.ofEquiv (Fin q) e
   ∀ r v, (wireWeight L (encodeEquation r) (Encodable.encode v) : ℝ) = G.questionWeight r v) ∧
  (yes → ∃ S : Strategy G, S.winProbability = 1) ∧
  (¬ yes → entangledValue G ≤ 914 / 1000) ∧
  (∀ W : Strategy G, ∃ S : Strategy RB,
    S.Alice = W.Alice ∧ S.Bob = W.Bob ∧ HEq S.state W.state ∧ GameDilation.IsProjective S ∧
    1 - S.winProbability ≤ 52000 * RecoveryIntegration.constant * (1 - W.winProbability))

set_option synthInstance.maxSize 980 in
-- All components use the same serialized game and its original base repetition.
theorem exact_verifier (e : F ≃ Fin q) (T : TraceTable F) (hq : 6400 ≤ Fintype.card F)
    (D : BaseGame.Layout X V) (C g : ℚ) (hC : 0 < C) (hg : 0 < g) (yes : Prop)
    (hYes : yes → FixedPerfect (F := F) D C g hC hg)
    (hNo : ¬ yes → FixedBound (F := F) D C g hC hg (914 / 1000)) :
    ExactVerifier e T D C g hC hg yes := by
  have hd := FixedWireLink.distinct_mass e T D C g hC hg
  refine ⟨PositiveVerifierWire.normalized _ hd.1 hd.2, ?_, ?_, ?_, ?_⟩
  · intro _ r v
    let : Encodable F := Encodable.ofEquiv (Fin q) e
    change (wireWeight (PositiveVerifierWire.support _)
      (encodeEquation r) (Encodable.encode v) : ℝ) = _
    rw [PositiveVerifierWire.wireWeight_eq _ (fun a ha => (hd.1 a ha).2)]
    exact FixedWireLink.wireWeights e T D C g hC hg r v
  · intro hy
    exact (FixedWireLink.perfect_iff e T D C g hC hg).2 (hYes hy)
  · intro hn
    exact (FixedWireLink.value_eq e T D C g hC hg).trans_le (hNo hn)
  · exact BaseRepeatedProjectiveRecovery.recover_serialized_repetition D e T C g hC hg hq

end GameEndpoint

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

set_option maxSynthPendingDepth 38 in
set_option synthInstance.maxSize 1700 in
-- Elaborate the compiled row type and its canonical variable order.
def MachineOutputSpec (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : ℚ) (hC : 0 < C) : Prop :=
  ∀ u : List Γ,
    let h := EJPrecisionBounds.bounds n
    let c := checks n k hk h M u
    let D := layout (n + 1) c M u
    let g := machineGap (n + 1) c M u (machineOutput n k hk h M u).2
    let hg := machineGap_pos (n + 1) c M u (tolerance_pos n k hk h M u)
    let _ := variableOrder (n + 1) c M u
    ExactVerifier e T D C g hC hg ((TM0.eval M u).Dom)

set_option maxSynthPendingDepth 38 in
set_option synthInstance.maxSize 1700 in
-- Elaborate both proofs at the same selected precision and rational coefficient.
theorem exists_exact_verifier_of_cutoff (e : F ≃ Fin q) (T : TraceTable F)
    (hq : 6400 ≤ Fintype.card F) (n : ℕ) (M : TM0.Machine Γ Λ)
    (hCut : UniformCutoff n (EJPrecisionBounds.bounds n) M) :
    ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧ ∃ k, ∃ hk : 0 < k,
      MachineOutputSpec e T n k hk M C hC := by
  obtain ⟨C, hC, hhalf, k, hk, hCases⟩ :=
    EJPrecisionVerifier.compiled_fixed_of_cutoff (F := F) n M hCut
  refine ⟨C, hC, hhalf, k, hk, ?_⟩
  intro u
  let := variableOrder (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  exact exact_verifier e T hq _ C _ hC _ _ (hCases u).1 (hCases u).2

set_option maxSynthPendingDepth 38 in
set_option synthInstance.maxSize 1700 in
-- No game or output bound appears in the reconstruction premise.
theorem exists_exact_verifier_of_reconstruction (e : F ≃ Fin q) (T : TraceTable F)
    (hq : 6400 ≤ Fintype.card F) (n : ℕ) (M : TM0.Machine Γ Λ)
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card (PrecisionActualSignCovariance.HSign n))
    (hRec : AmbientReconstruction n (EJPrecisionBounds.bounds n) M) :
    ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧ ∃ k, ∃ hk : 0 < k,
      MachineOutputSpec e T n k hk M C hC :=
  exists_exact_verifier_of_cutoff e T hq n M
    (uniform_cutoff n (EJPrecisionBounds.bounds n) M hr hRec)

open ExecutableFieldTables

def pinnedRank : ℕ := 10 ^ 12

set_option maxSynthPendingDepth 38 in
set_option synthInstance.maxSize 1700 in
-- Use literal finite tables and a fixed large enough rank for every input.
theorem exists_pinned_output_of_reconstruction (M : TM0.Machine Γ Λ)
    (hRec : AmbientReconstruction pinnedRank (EJPrecisionBounds.bounds pinnedRank) M) :
    ∃ e : Fin 8192 ≃ GaloisField 2 13, ∃ P : Certified 8192 (GaloisField 2 13) e,
      let _ := labelField P.tables e P.valid
      let _ := charTwo P.tables e P.valid
      let _ := algebra P.tables e P.valid
      let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
      ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧ ∃ k, ∃ hk : 0 < k,
        MachineOutputSpec labelEquiv T pinnedRank k hk M C hC := by
  obtain ⟨e, ⟨P⟩⟩ := exists_pinned_tables
  let := labelField P.tables e P.valid
  let := charTwo P.tables e P.valid
  let := algebra P.tables e P.valid
  let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
  have hq : 6400 ≤ Fintype.card (Label 8192) := by
    rw [Fintype.card_congr (labelEquiv : Label 8192 ≃ Fin 8192), Fintype.card_fin]
    decide
  have hr : 10 ^ (12 : ℕ) ≤ Fintype.card (PrecisionActualSignCovariance.HSign pinnedRank) := by
    rw [Fintype.card_fin]
    unfold pinnedRank
    omega
  exact ⟨e, P, exists_exact_verifier_of_reconstruction labelEquiv T hq pinnedRank M hr hRec⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionVerifierEndpoint
