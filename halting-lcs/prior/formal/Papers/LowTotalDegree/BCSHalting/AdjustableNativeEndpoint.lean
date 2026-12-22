module

public import Papers.LowTotalDegree.BCSHalting.AdjustableNativeWire
public import Papers.LowTotalDegree.BCSHalting.Theorem2
import Mathlib.Tactic

/-! The native adjustable reduction at every fixed real target strictly
above the exact manuscript root. Its three rational scheduling constants
are fixed across program inputs, without requiring a real input encoder. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.AdjustableNativeEndpoint

open Turing RationalComparisonRows VerifierWireFormat NumericWireCode PrimitiveGaussianCodes
open PrecisionFixedVerifier PrecisionUniformFromRankModel PrecisionMachineChecks
open PrecisionAdjustableVerifier AdjustableNativeWire
open MatrixMachineVerifier MatrixMachineBase MatrixMachineGap
open AdjustableVerifierRepetition ComparisonAdjustableGap
open UniversalTM0Pipeline (Program)
open UniversalTM0TapeComputability (programTape programTape_computable)
open UniversalFiniteTM0 (machine)
open PrecisionVerifierEndpoint (pinnedRank)
open ExecutableFieldTables

variable {F X V : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
  [Encodable X] [Encodable V] {q : ℕ}

set_option synthInstance.maxSize 1000 in
set_option maxHeartbeats 600000 in
-- The transport preserves the dependent answer alphabets at the chosen count.
private theorem support_atCount (e : F ≃ Fin q) (T : TraceTable F) (D : BaseGame.Layout X V)
    (C cap g α : ℚ) (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g)
    (hα : 0 < α) (hα₁ : α < 1) (r : ℕ) (hr : 0 < r)
    (he : r = copyCountAt V C cap g) :
    PositiveVerifierWire.support (AdjustableVerifierSerialization.serialize e T
      (RepeatedAffineData.data (BaseAffineData.data D) r) (BaseToRevisedVerifier.repeatedWidth D)
      hr α hα hα₁) = rows e T D C cap g α hC hcap hg hα hα₁ := by
  subst r
  rfl

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Primcodable Γ] [Primcodable Λ]

set_option maxSynthPendingDepth 50 in
set_option synthInstance.maxSize 1700 in
set_option maxHeartbeats 1600000 in
-- Elaborate the finite signed-row alphabet at the same machine/precision/input tuple.
def endpointRows (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C cap α : ℚ) (hC : 0 < C) (hcap : 0 < cap)
    (hα : 0 < α) (hα₁ : α < 1) (u : List Γ) : List WireRow :=
  let h := EJPrecisionBounds.bounds n
  let c := checks n k hk h M u
  let D := layout (n + 1) c M u
  let g := machineGap (n + 1) c M u (machineOutput n k hk h M u).2
  let hg := machineGap_pos (n + 1) c M u (tolerance_pos n k hk h M u)
  let _ := variableOrder (n + 1) c M u
  rows e T D C cap g α hC hcap hg hα hα₁

set_option maxSynthPendingDepth 50 in
set_option synthInstance.maxSize 1700 in
set_option maxHeartbeats 2000000 in
-- Track the real verifier's dependent repetition type through numeric scheduling.
theorem exactEmitter (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C cap α : ℚ) (hC : 0 < C) (hcap : 0 < cap)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ emit : List Γ → List RowCode, Computable emit ∧ ∀ u,
      (emit u).map realize = endpointRows e T n k hk M C cap α hC hcap hα hα₁ u := by
  let s := ofRat (effectiveCoefficient C cap)
  have hs : 0 < ratValue s := (ratValue_ofRat _).symm ▸ effectiveCoefficient_pos C cap hC hcap
  refine ⟨NumericAdjustableWire.positiveRows e T n k hk M s α,
    NumericAdjustableWire.positiveRows_computable e T n k hk M s α, ?_⟩
  intro u
  let h := EJPrecisionBounds.bounds n
  let c := checks n k hk h M u
  let P := layout (n + 1) c M u
  let g := machineGap (n + 1) c M u (machineOutput n k hk h M u).2
  let hg := machineGap_pos (n + 1) c M u (tolerance_pos n k hk h M u)
  let _ := variableOrder (n + 1) c M u
  let r := NumericRepetitionCount.copies n k hk M s u
  have he : r = copyCountAt (NumericComparisonParity.Y n k hk M u) C cap g := by
    dsimp only [r]
    rw [NumericRepetitionCount.copies_exact n k hk M s u hs,
      BaseMachineGapNumeric.numericGap_exact, show ratValue s = effectiveCoefficient C cap from
        ratValue_ofRat _]
    rfl
  rw [NumericAdjustableWire.positiveRows, map_positive_filter]
  change PositiveVerifierWire.support
    ((NumericAdjustableWire.adjustedRows e T n k hk M s α u).map realize) = _
  rw [NumericAdjustableWire.rows_exact_at e T n k hk M s α hα hα₁ u hs]
  exact support_atCount e T P C cap g α hC hcap hg hα hα₁ r
    (MachineNumericCopies.copies_pos n k hk M s u hs) he

set_option maxSynthPendingDepth 50 in
set_option synthInstance.maxSize 1700 in
def MachineOutputSpec (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C cap α : ℚ) (hC : 0 < C) (hcap : 0 < cap)
    (hα : 0 < α) (hα₁ : α < 1) (target : ℝ) : Prop :=
  ∀ u : List Γ,
    let h := EJPrecisionBounds.bounds n
    let c := checks n k hk h M u
    let D := layout (n + 1) c M u
    let g := machineGap (n + 1) c M u (machineOutput n k hk h M u).2
    let hg := machineGap_pos (n + 1) c M u (tolerance_pos n k hk h M u)
    let _ := variableOrder (n + 1) c M u
    ExactVerifier e T D C cap g α hC hcap hg hα hα₁ ((TM0.eval M u).Dom) target

set_option maxSynthPendingDepth 50 in
set_option synthInstance.maxSize 1700 in
-- Use the single uniform cutoff and globally chosen rational weights.
theorem exists_machine_of_cutoff (e : F ≃ Fin q) (T : TraceTable F)
    (hq : 6400 ≤ Fintype.card F) (n : ℕ) (M : TM0.Machine Γ Λ)
    (hCut : UniformCutoff n (EJPrecisionBounds.bounds n) M) (target : ℝ) (ht : threshold < target) :
    ∃ C cap α : ℚ, ∃ (hC : 0 < C) (hcap : 0 < cap) (hα : 0 < α) (hα₁ : α < 1),
      ∃ k, ∃ hk : 0 < k, MachineOutputSpec e T n k hk M C cap α hC hcap hα hα₁ target := by
  obtain ⟨C, α, cap, hC, hcap, hα, hα₁, k, hk, hCases⟩ :=
    exists_compiled_adjustable (F := F) n (EJPrecisionBounds.bounds n) M hCut target ht
  refine ⟨C, cap, α, hC, hcap, hα, hα₁, k, hk, ?_⟩
  intro u
  let := variableOrder (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  exact exact_verifier e T hq _ C cap _ α hC hcap _ hα hα₁ _ target (hCases u).1 (hCases u).2

def PairedOutputSpec (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (C cap α : ℚ) (hC : 0 < C) (hcap : 0 < cap) (hα : 0 < α) (hα₁ : α < 1)
    (target : ℝ) : Prop :=
  MachineOutputSpec e T n k hk machine C cap α hC hcap hα hα₁ target ∧
    ∃ emit : Program × ℕ → List RowCode, Computable emit ∧ ∀ p,
      (emit p).map realize = endpointRows e T n k hk machine C cap α hC hcap hα hα₁
        (programTape (Theorem2.programWithInput p)) ∧
      ((TM0.eval machine (programTape (Theorem2.programWithInput p))).Dom ↔
        (p.1.eval p.2).Dom)

set_option maxSynthPendingDepth 50 in
set_option synthInstance.maxSize 1700 in
-- Reuse the fixed finite universal machine and its literal certified arithmetic tables.
theorem exists_pinned_paired_output (target : ℝ) (ht : threshold < target) :
    ∃ e : Fin 8192 ≃ GaloisField 2 13, ∃ P : Certified 8192 (GaloisField 2 13) e,
      let _ := labelField P.tables e P.valid
      let _ := charTwo P.tables e P.valid
      let _ := algebra P.tables e P.valid
      let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
      ∃ C cap α : ℚ, ∃ (hC : 0 < C) (hcap : 0 < cap) (hα : 0 < α) (hα₁ : α < 1),
        ∃ k, ∃ hk : 0 < k,
          PairedOutputSpec labelEquiv T pinnedRank k hk C cap α hC hcap hα hα₁ target := by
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
  have hCut := uniform_cutoff pinnedRank (EJPrecisionBounds.bounds pinnedRank) machine hr
    Theorem2.ambient_reconstruction
  obtain ⟨C, cap, α, hC, hcap, hα, hα₁, k, hk, hSem⟩ :=
    exists_machine_of_cutoff labelEquiv T hq pinnedRank machine hCut target ht
  obtain ⟨emit, hEmit, hRows⟩ :=
    exactEmitter labelEquiv T pinnedRank k hk machine C cap α hC hcap hα hα₁
  let tape := programTape ∘ Theorem2.programWithInput
  refine ⟨e, P, C, cap, α, hC, hcap, hα, hα₁, k, hk, hSem, emit ∘ tape,
    hEmit.comp (programTape_computable.comp Theorem2.programWithInput_computable), ?_⟩
  intro p
  exact ⟨hRows (tape p), (UniversalFiniteTM0.machine_dom (Theorem2.programWithInput p)).trans
    (by rw [Theorem2.programWithInput_eval])⟩

end Papers.LowTotalDegree.BCSHalting.AdjustableNativeEndpoint
