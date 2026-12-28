import NativeRevisionConsequencesTraceEmit
import NativeRevisionGenericBackend

/-! Negative trilinear bound on the actual serialized row list, independent
of the positive signed-witness construction. -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
namespace HaltingLCS.NativeRevisionConsequencesTraceNegative
open NativeOrderedEmitter (originalWeightedRows)
open Classical Matrix QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (Word)
open NativeLocalTemplates NativePackedActive LocalWeighted
open OrderedEmitValue SortedBaseRows ExplicitCompiler
open NativeRowSyntax (FinalWord encodeFinal)
open NativeFinalListGame (decode)
open NativeRevisionArbitraryRepetition NativeRevisionGenericBackend
open NativeRevisionConsequencesTraceEmit
open scoped Matrix.Norms.L2Operator
noncomputable section

def traceListAverage {N : Type} [Fintype N] (L : List FinalRow)
    (O : Name → Matrix N N ℂ) : Matrix N N ℂ :=
  (L.length : ℝ)⁻¹ • ∑ i : Fin L.length, literalProduct O (L[i.val]'i.isLt)

theorem all_large_trace_negative (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      ∀ {I R : Type} [DecidableEq I] [DecidableEq R] [Fintype I] [Fintype R]
        (rels : R → Word I) (W : Word I) (ν : R → ℚ)
        (hν : ∀ i, 0 < ν i) (hν₁ : ∑ i, ν i = 1)
        (hRel : ∀ i, (rels i).length ≤ 5) (hW : W.length ≤ 5)
        (L : ℕ) (x : SignedInput)
        (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
        (hValid : ∀ y ∈ x.1, ValidMass y.2)
        (_F : BackendFidelity rels W ν L x),
        MeanSeparation rels W ν δ →
        (∀ row ∈ compileCompactFinal L k x, NativeFinalListGame.ValidEncodedRow row) ∧
        let out := (compileCompactFinal L k x).map decode
        ∃ N : Nonempty (Fin out.length), let _ := N
        entangledValue (NativeFinalListGame.game out) ≤ (9134/10000 : ℝ) ∧
        ∀ {N : Type} [Fintype N] [Nonempty N] (O : Name → Matrix N N ℂ),
          (∀ v, ‖O v‖ ≤ 1) →
          ‖(traceListAverage out O).trace / (Fintype.card N : ℂ)‖ ≤ ε := by
  classical
  let gap := localGap (uniformBound 5) δ / 2
  have hg : 0 < gap := div_pos (localGap_pos _ (uniformBound_positive 5) δ hδ) (by norm_num)
  obtain ⟨k₀,hk₀,hAmp⟩ := all_large_simultaneous gap ε hg hε
  refine ⟨k₀,hk₀,?_⟩
  intro k hk I R _ _ _ _ rels W ν hν hν₁ hRel hW L x h hs hValid F hno
  let raw := literalCopyArray (originalWeightedRows (compactRows (compileSigned L x)))
  let c := sortAll raw
  let G : ActiveFidelity (uniformLayout rels W ν) c (usedNames (compileSigned L x)).length :=
    F.copiedActive
  let hn := uniformRowNonempty rels W ν hν
  let hc : Nonempty (Fin c.size) := ⟨G.rowEquiv.symm (Classical.choice hn)⟩
  let _ : Nonempty (Fin c.size) := hc
  let _ : Nonempty (uniformRow rels W ν) := hn
  have hwire : compileCompactFinal L k x = (emit c k).map encodeFinal :=
    compileCompactFinal_exact L k x h hs hValid
  have hShape : ∀ row ∈ compileCompactFinal L k x, NativeFinalListGame.ValidEncodedRow row := by
    rw [hwire]
    exact NativeFinalListGame.encodedRow_valid c k
  have he : (compileCompactFinal L k x).map decode = emit c k := by
    rw [hwire,List.map_map,show decode ∘ encodeFinal = id from
      funext NativeFinalListGame.decode_encode,List.map_id]
  refine ⟨hShape,?_⟩
  rw [he]
  refine ⟨NativeFinalListGame.emit_nonempty c k,?_⟩
  have hSound := (local_uniform_soundness rels W ν hν hν₁ δ hδ hno 5 hRel hW).2.2
  have hb : gap ≤ 1 - entangledValue (BaseGame.game (uniformLayout rels W ν)) := by
    change entangledValue (BaseGame.game (uniformLayout rels W ν)) ≤ 1 - gap at hSound
    linarith only [hSound]
  let D := ConcreteBaseLayout.layout c (usedNames (compileSigned L x)).length G.fit G.sorted
  have hD := hb.trans (sub_le_sub_left G.value_le 1)
  obtain ⟨ha,hb'⟩ := hAmp k hk D (ConcreteBaseLayout.layout_width c
      (usedNames (compileSigned L x)).length G.fit G.sorted) hD
  refine ⟨?_,?_⟩
  · rw [← NativeFinalListGame.emitted_value_eq_list c (usedNames (compileSigned L x)).length
      k G.fit G.sorted, emittedGame_value_eq]
    exact ha
  · intro N _ _ O hO
    exact (emitted_trace_bound c (usedNames (compileSigned L x)).length G.fit G.sorted k O hO).trans hb'
end
end HaltingLCS.NativeRevisionConsequencesTraceNegative
#print axioms HaltingLCS.NativeRevisionConsequencesTraceNegative.all_large_trace_negative
