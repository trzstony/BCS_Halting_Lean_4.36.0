import NativeChartGameConsequences
import NativeFinalListGame

/-! Apply the quantitative and perfect branches to the exact same compact
row array; the final value is that of the decoded literal output alone. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open HaltingLCS.NormalizedTiling HaltingLCS.LocalWeighted HaltingLCS.NativeLocalTemplates
open HaltingLCS.OrderedEmitValue HaltingLCS.SortedBaseRows HaltingLCS.NativePackedActive
open HaltingLCS.DesignatedCorner (HasDesignatedPeriodicTiling)
open HaltingLCS.NativeRowSyntax (encodeFinal FinalWord)
open HaltingLCS.NativeFinalListGame (decode)
open ExplicitCompiler

noncomputable section
variable {r : ℕ} {hr : 4 < r}

theorem compactLiteralPeriodic_ofFidelity
    (hRank : 10^(12 : ℕ) ≤ r) (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ k : ℕ, 0 < k ∧ ∀ {T : Wang.TileSet} {marks : Finset (Fin T.length)}
      (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A)
      (L : ℕ) (x : SignedInput)
      (_h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (_hs : 4 * x.2.length + 3 ≤ L)
      (_hValid : ∀ y ∈ x.1, ValidMass y.2)
      (_F : NativeSemanticCompactFidelity A P L x),
      let out := (compileCompactFinal L k x).map decode
      ∃ N : Nonempty (Fin out.length), let _ := N
      (HasDesignatedPeriodicTiling T marks →
        ∃ m, 0 < m ∧ Nonempty (HaltingLCS.Positive.LiteralSolution out m)) ∧
      (¬ HasDesignatedPeriodicTiling T marks →
        entangledValue (NativeFinalListGame.game out) ≤ (9135/10000 : ℝ)) := by
  classical
  obtain ⟨k,hk,hNeg⟩ := uniform_native_nonperiodic_active_9135 hRank hPeriodic
  refine ⟨k,hk,?_⟩
  intro T marks A P L x h hs hValid F
  let raw := literalCopyArray (NativeCompactRows L x)
  let c := sortAll raw
  let G : ActiveFidelity (nativeBaseLayout A P) c (NativeCompactNames L x) := F.copiedActive
  let hSource := uniformRowNonempty (nativePresentationWord A P) (nativeMarker A)
    (nativePresentationWeight A P) (nativePresentationWeight_pos A P)
  let hc : Nonempty (Fin c.size) := ⟨G.rowEquiv.symm (Classical.choice hSource)⟩
  let _ : Nonempty (Fin c.size) := hc
  have he : (compileCompactFinal L k x).map decode = emit c k := by
    rw [compileCompactFinal_exact L k x h hs hValid]
    change ((orderedEmit raw k).map encodeFinal).map decode = _
    rw [List.map_map, show decode ∘ encodeFinal = id from
      funext NativeFinalListGame.decode_encode, List.map_id]
    rfl
  rw [he]
  let hOut := NativeFinalListGame.emit_nonempty c k
  refine ⟨hOut, fun hyes => ?_,fun hno => ?_⟩
  · obtain ⟨_,hh⟩ := native_compact_compiler_positive_of_base_operator A P L k x h hs hValid F
      (nativeBaseOperator_of_periodic A P hyes)
    exact hh
  · rw [← NativeFinalListGame.emitted_value_eq_list c (NativeCompactNames L x) k G.fit G.sorted]
    exact hNeg hno A P c (NativeCompactNames L x) G

theorem compactLiteralShape_ofFidelity {T : Wang.TileSet} {marks : Finset (Fin T.length)}
    (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A)
    (L k : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
    (hValid : ∀ y ∈ x.1, ValidMass y.2)
    (F : NativeSemanticCompactFidelity A P L x) :
    Nonempty (Fin (compileCompactFinal L k x).length) ∧
    ∀ row : FinalWord, row ∈ compileCompactFinal L k x →
      NativeFinalListGame.ValidEncodedRow row := by
  classical
  let raw := literalCopyArray (NativeCompactRows L x)
  let c := sortAll raw
  let G : ActiveFidelity (nativeBaseLayout A P) c (NativeCompactNames L x) := F.copiedActive
  let hSource := uniformRowNonempty (nativePresentationWord A P) (nativeMarker A)
    (nativePresentationWeight A P) (nativePresentationWeight_pos A P)
  let _ : Nonempty (Fin c.size) := ⟨G.rowEquiv.symm (Classical.choice hSource)⟩
  have he : compileCompactFinal L k x = (emit c k).map encodeFinal :=
    compileCompactFinal_exact L k x h hs hValid
  rw [he,List.length_map]
  exact ⟨NativeFinalListGame.emit_nonempty c k, NativeFinalListGame.encodedRow_valid c k⟩


end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.compactLiteralPeriodic_ofFidelity

#print axioms HaltingLCS.NativeBasisParametricJoint.compactLiteralShape_ofFidelity
