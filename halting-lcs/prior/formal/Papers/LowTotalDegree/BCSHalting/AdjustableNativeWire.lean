module

public import Papers.LowTotalDegree.BCSHalting.NumericAdjustableWire
public import Papers.LowTotalDegree.BCSHalting.AdjustableSharpRecovery
public import Papers.LowTotalDegree.BCSHalting.PrecisionAdjustableVerifier
import Mathlib.Tactic

/-! Combine the exact adjustable row law with attained completeness,
the target-value bound, and sharp state-preserving recovery. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.AdjustableNativeWire

open BaseGame QuantumParallelRepetition ThreeVariableVerifierCore
open VerifierWireFormat RationalComparisonRows
open AdjustableVerifierRepetition PrecisionAdjustableVerifier
open AdjustableVerifierSerialization (rationalAt)
open AdjustableVerifierRecovery (ratio)

variable {F X V : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
  [Encodable X] [Encodable V] {q : ℕ}

abbrev repeated (D : Layout X V) (C cap g : ℚ) :=
  RepeatedAffineData.data (BaseAffineData.data D) (copyCountAt V C cap g)

set_option synthInstance.maxSize 900 in
abbrev representedGame (e : F ≃ Fin q) (T : TraceTable F) (D : Layout X V)
    (C cap g α : ℚ) (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g)
    (hα : 0 < α) (hα₁ : α < 1) :=
  ThreeVariableVerifierCore.game (rationalAt e T (repeated D C cap g)
    (BaseToRevisedVerifier.repeatedWidth D) (copyCountAt_pos C cap g hC hcap hg) α hα hα₁)

set_option synthInstance.maxSize 900 in
/-- The actual ordered adjustable row table, retaining precisely its positive weights. -/
def rows (e : F ≃ Fin q) (T : TraceTable F) (D : Layout X V)
    (C cap g α : ℚ) (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g)
    (hα : 0 < α) (hα₁ : α < 1) : List WireRow :=
  PositiveVerifierWire.support (AdjustableVerifierSerialization.serialize e T (repeated D C cap g)
    (BaseToRevisedVerifier.repeatedWidth D) (copyCountAt_pos C cap g hC hcap hg) α hα hα₁)

set_option synthInstance.maxSize 1200 in
-- Tie serialization, completeness, value, and recovery to the identical dependent game.
def ExactVerifier (e : F ≃ Fin q) (T : TraceTable F) (D : Layout X V)
    (C cap g α : ℚ) (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g)
    (hα : 0 < α) (hα₁ : α < 1) (yes : Prop) (target : ℝ) : Prop :=
  let L := rows e T D C cap g α hC hcap hg hα hα₁
  let G := representedGame e T D C cap g α hC hcap hg hα hα₁
  let RB := (BaseGame.game D).repeat (copyCountAt V C cap g)
  ((∀ r ∈ L, Function.Injective r.atSlot ∧ 0 < r.mass) ∧ (L.map WireRow.mass).sum = 1) ∧
  (let _ : Encodable F := Encodable.ofEquiv (Fin q) e
   ∀ r v, (wireWeight L (encodeEquation r) (Encodable.encode v) : ℝ) = G.questionWeight r v) ∧
  (yes → ∃ S : Strategy G, S.winProbability = 1) ∧
  (¬ yes → entangledValue G ≤ target) ∧
  (∀ W : Strategy G, ∃ S : Strategy RB,
    S.Alice = W.Alice ∧ S.Bob = W.Bob ∧ HEq S.state W.state ∧ GameDilation.IsProjective S ∧
    1 - S.winProbability ≤ 1040 * RecoverySharpConstant.constant * ratio (α : ℝ) *
      (1 - W.winProbability))

set_option synthInstance.maxSize 1400 in
set_option maxSynthPendingDepth 45 in
set_option maxHeartbeats 1800000 in
-- Both descriptions have the same typed repeated variables and native row distribution.
theorem exact_verifier (e : F ≃ Fin q) (T : TraceTable F) (hq : 6400 ≤ Fintype.card F)
    (D : Layout X V) (C cap g α : ℚ) (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g)
    (hα : 0 < α) (hα₁ : α < 1) (yes : Prop) (target : ℝ)
    (hYes : yes → MatrixMachineVerifier.AdjustablePerfect (F := F) D C cap g α hC hcap hg hα hα₁)
    (hNo : ¬ yes → AdjustableBound (F := F) D C cap g α hC hcap hg hα hα₁ target) :
    ExactVerifier e T D C cap g α hC hcap hg hα hα₁ yes target := by
  let P := repeated D C cap g
  let hb := BaseToRevisedVerifier.repeatedWidth D (n := copyCountAt V C cap g)
  let hk := copyCountAt_pos (V := V) C cap g hC hcap hg
  have hRows := AdjustableVerifierWireLaw.row_properties e T P hb hk α hα hα₁
  have hNorm := AdjustableVerifierWireLaw.rows_normalized e T P hb hk α hα hα₁
  refine ⟨PositiveVerifierWire.normalized _ hRows hNorm, ?_, ?_, ?_, ?_⟩
  · intro _ r v
    let : Encodable F := Encodable.ofEquiv (Fin q) e
    let : DecidableEq (Variable (F := F) P) := Encodable.decidableEqOfEncodable _
    let code := AdjustableVerifierSerialization.codeAt e T P hb hk α hα hα₁
    change (wireWeight (PositiveVerifierWire.support (serialize code))
      (encodeEquation r) (Encodable.encode v) : ℝ) =
        (ThreeVariableVerifierCore.game (rationalAt e T P hb hk α hα hα₁)).questionWeight r v
    have hNonneg : ∀ a ∈ serialize code, 0 ≤ a.mass := by
      intro a ha
      exact (hRows a ha).2
    rw [PositiveVerifierWire.wireWeight_eq _ hNonneg, VerifierWireFormat.wireWeight_eq]
    exact (RationalVerifierCode.pairWeight_eq code r v).symm
  · intro hy
    exact (AdjustableVerifierWireLaw.exists_perfect_iff e T P hb hk α hα hα₁).2 (hYes hy)
  · intro hn
    exact (AdjustableVerifierSerialization.value_eq e T P hb hk α hα hα₁).trans_le (hNo hn)
  · intro W
    obtain ⟨U, hUA, hUB, hUρ, hUP, hUL⟩ :=
      AdjustableSharpRecovery.serialized_recovery e T P hb hk α hα hα₁ hq W
    obtain ⟨S, hSA, hSB, hSρ, hSP, hSL⟩ :=
      BaseRepeatedProjectiveRecovery.to_repeated_base D (copyCountAt V C cap g) U hUP
    exact ⟨S, hSA.trans hUA, hSB.trans hUB, hSρ.trans hUρ, hSP,
      (sub_le_sub_left hSL 1).trans hUL⟩

end Papers.LowTotalDegree.BCSHalting.AdjustableNativeWire
