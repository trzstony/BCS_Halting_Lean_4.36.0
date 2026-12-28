import NativeRevisionArbitraryRepetition
import NativeCompactTaggedDigitization
import NativeFinalListGame
import NativeRevisionExactCounts

/-! Uniform, degree-independent end of the actual compiler. Its hypotheses
are the *same* finite weighted presentation, exact serialized occurrence
fidelity, and either its finite quotient or its mean defect. This separates
the genuinely new quadratic analytic gap from the old degree-eight
presentation. No final theorem may retain these hypotheses. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionGenericBackend

open NativeOrderedEmitter (originalWeightedRows)
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open HaltingGroupWitness (Word value)
open NativeLocalTemplates NativePackedActive LocalWeighted
open OrderedEmitValue SortedBaseRows ExplicitCompiler
open NativeRowSyntax (FinalWord encodeFinal)
open NativeFinalListGame (decode)
open NativeRevisionTighterGap NativeRevisionArbitraryRepetition

noncomputable section

def FiniteSeparation {I R : Type} (rels : R → Word I) (W : Word I) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : I → Q),
    (∀ i, value f (rels i) = 1) ∧ value f W ≠ 1

/-- This certificate does not assert that the source is the old polynomial
system. Any finite-alphabet presentation can supply the identical interface. -/
abbrev BackendFidelity {I R : Type} [DecidableEq I] [DecidableEq R] [Fintype R]
    (rels : R → Word I) (W : Word I) (ν : R → ℚ) (L : ℕ) (x : SignedInput) :=
  WeightedActiveFidelity (LocalWeighted.layout rels W) (copyWeight rels W ν)
    (originalWeightedRows (compactRows (compileSigned L x)))
    (usedNames (compileSigned L x)).length

/-- Build the generic certificate from the exact serialized list,
not from a separately chosen semantically similar presentation. -/
def fidelity_of_encoding {A Z R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
    (wire : A ↪ Z) (enc : Z ↪ List Bool) (z : EncodedInput Z)
    (rels : R → EncodedWord A) (marker : EncodedWord A) (weights : R → ℚ)
    (e : R ≃ Fin z.1.length)
    (hRels : ∀ i, (rels i).map (LocalWeighted.Rename.signedName wire) = (z.1.get (e i)).1)
    (hMarker : marker.map (LocalWeighted.Rename.signedName wire) = z.2)
    (hWeights : ∀ i, weights i = ratMass (z.1.get (e i)).2)
    (L : ℕ) (hLen : ∀ y ∈ (digitize enc z).1, 2 * y.1.length ≤ L)
    (hMarkLen : 4 * (digitize enc z).2.length + 3 ≤ L)
    (hValid : ∀ y ∈ (digitize enc z).1, ValidMass y.2)
    (hPos : ∀ i, 0 < weights i) :
    BackendFidelity rels marker weights L (digitize enc z) :=
  nativeEncodedCompactWeightedFidelity wire enc z rels marker weights e hRels hMarker
    hWeights L hLen hMarkLen hValid hPos

/-- Completeness, shape and nonemptiness do not require a soundness
estimate, nor any minimum repetition count. -/
theorem positive_backend_any {I R : Type} [DecidableEq I] [DecidableEq R] [Fintype R]
    (rels : R → Word I) (W : Word I) (ν : R → ℚ) (hν : ∀ i, 0 < ν i)
    (L k : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
    (hValid : ∀ y ∈ x.1, ValidMass y.2)
    (F : BackendFidelity rels W ν L x) :
    (∀ row ∈ compileCompactFinal L k x, NativeFinalListGame.ValidEncodedRow row) ∧
    let out := (compileCompactFinal L k x).map decode
    ∃ N : Nonempty (Fin out.length), let _ := N
      FiniteSeparation rels W → ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution out d) := by
  classical
  let raw := literalCopyArray (originalWeightedRows (compactRows (compileSigned L x)))
  let c := sortAll raw
  let hn := uniformRowNonempty rels W ν hν
  let hRaw : Nonempty (Fin raw.size) := ⟨F.copyEquiv.symm (Classical.choice hn)⟩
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
  have hc : Nonempty (Fin c.size) := ⟨Fin.cast (sortAll_size raw).symm (Classical.choice hRaw)⟩
  let _ : Nonempty (Fin c.size) := hc
  refine ⟨NativeFinalListGame.emit_nonempty c k,fun hyes => ?_⟩
  obtain ⟨Q,hQ,hFin,f,hR,hMark⟩ := hyes
  let : Group Q := hQ
  let : Finite Q := hFin
  exact F.copied_positive_solution k hRaw
    (quotient_uniform_operator_solution rels W ν f hR hMark)

/-- Join exact row transport to the strictly checked mean-defect conversion
and a repetition threshold uniform across all finite presentations. -/
theorem all_large_backend (δ : ℝ) (hδ : 0 < δ) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      ∀ {I R : Type} [DecidableEq I] [DecidableEq R] [Fintype I] [Fintype R]
        (rels : R → Word I) (W : Word I) (ν : R → ℚ)
        (_hν : ∀ i, 0 < ν i) (_hν₁ : ∑ i, ν i = 1)
        (_hRel : ∀ i, (rels i).length ≤ 5) (_hW : W.length ≤ 5)
        (L : ℕ) (x : SignedInput)
        (_h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (_hs : 4 * x.2.length + 3 ≤ L)
        (_hValid : ∀ y ∈ x.1, ValidMass y.2)
        (_F : BackendFidelity rels W ν L x),
        (∀ row ∈ compileCompactFinal L k x, NativeFinalListGame.ValidEncodedRow row) ∧
        let out := (compileCompactFinal L k x).map decode
        ∃ N : Nonempty (Fin out.length), let _ := N
        (FiniteSeparation rels W → ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution out d)) ∧
        (MeanSeparation rels W ν δ →
          entangledValue (NativeFinalListGame.game out) ≤ (9134/10000 : ℝ)) := by
  classical
  let gap := localGap (uniformBound 5) δ / 2
  have hg : 0 < gap := div_pos (localGap_pos _ (uniformBound_positive 5) δ hδ) (by norm_num)
  obtain ⟨k₀,hk₀,hAmp⟩ := all_large_literal_comparison gap hg
  refine ⟨k₀,hk₀,?_⟩
  intro k hk I R _ _ _ _ rels W ν hν hν₁ hRel hW L x h hs hValid F
  let raw := literalCopyArray (originalWeightedRows (compactRows (compileSigned L x)))
  let c := sortAll raw
  let G : ActiveFidelity (uniformLayout rels W ν) c (usedNames (compileSigned L x)).length :=
    F.copiedActive
  let hn := uniformRowNonempty rels W ν hν
  let hRaw : Nonempty (Fin raw.size) := ⟨F.copyEquiv.symm (Classical.choice hn)⟩
  let hc : Nonempty (Fin c.size) := ⟨G.rowEquiv.symm (Classical.choice hn)⟩
  let _ : Nonempty (Fin c.size) := hc
  let _ : Nonempty (uniformRow rels W ν) := hn
  have hwire : compileCompactFinal L k x = (emit c k).map encodeFinal :=
    compileCompactFinal_exact L k x h hs hValid
  have hShape : ∀ row ∈ compileCompactFinal L k x, NativeFinalListGame.ValidEncodedRow row := by
    rw [hwire]
    exact NativeFinalListGame.encodedRow_valid c k
  have he : (compileCompactFinal L k x).map decode = emit c k := by
    rw [hwire,List.map_map, show decode ∘ encodeFinal = id from
      funext NativeFinalListGame.decode_encode, List.map_id]
  refine ⟨hShape,?_⟩
  rw [he]
  refine ⟨NativeFinalListGame.emit_nonempty c k,fun hyes => ?_,fun hno => ?_⟩
  · obtain ⟨Q,hQ,hFin,f,hR,hMark⟩ := hyes
    let : Group Q := hQ
    let : Finite Q := hFin
    have hBase := quotient_uniform_operator_solution rels W ν f hR hMark
    exact F.copied_positive_solution k hRaw hBase
  · have hSound := (local_uniform_soundness rels W ν hν hν₁ δ hδ hno 5 hRel hW).2.2
    have hb : gap ≤ 1 - entangledValue (BaseGame.game (uniformLayout rels W ν)) := by
      change entangledValue (BaseGame.game (uniformLayout rels W ν)) ≤ 1 - gap at hSound
      linarith only [hSound]
    have hEmit := hAmp k hk c (usedNames (compileSigned L x)).length G.fit G.sorted
      (hb.trans (sub_le_sub_left G.value_le 1))
    rwa [NativeFinalListGame.emitted_value_eq_list c (usedNames (compileSigned L x)).length
      k G.fit G.sorted] at hEmit

end
end HaltingLCS.NativeRevisionGenericBackend

#print axioms HaltingLCS.NativeRevisionGenericBackend.fidelity_of_encoding
#print axioms HaltingLCS.NativeRevisionGenericBackend.positive_backend_any
#print axioms HaltingLCS.NativeRevisionGenericBackend.all_large_backend
