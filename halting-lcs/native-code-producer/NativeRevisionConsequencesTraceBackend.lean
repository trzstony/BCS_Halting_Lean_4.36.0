import NativeRevisionConsequencesTraceNegative
import NativeRevisionConsequencesTraceLiteralSigned
import NativeRevisionConsequencesTraceLocalSigned
import NativeRevisionGenericBackend

/-! Both trace promises refer to precisely the same executable rows as
the revised compiler. Positive signedness follows the exact finite model,
and the negative estimate applies to arbitrary contractions. -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesTraceBackend
open NativeOrderedEmitter (originalWeightedRows)
open Classical Matrix QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (Word value)
open NativeLocalTemplates NativePackedActive LocalWeighted
open OrderedEmitValue SortedBaseRows ExplicitCompiler
open NativeRowSyntax (FinalWord encodeFinal)
open NativeFinalListGame (decode)
open NativeRevisionTighterGap NativeRevisionArbitraryRepetition
open NativeRevisionGenericBackend
open NativeRevisionConsequencesTraceEmit NativeRevisionConsequencesTraceSignedPermutation
open NativeRevisionConsequencesTraceNegative
open NativeRevisionConsequencesTraceLocalSigned NativeRevisionConsequencesTraceLiteralSigned
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section

/-- The positive solution is an admissible contraction assignment and its
normalized trace statistic is exactly one on a nonempty list. -/
theorem literal_solution_trace_one (L : List FinalRow) [Nonempty (Fin L.length)]
    {d : ℕ} (hd : 0 < d) (S : Positive.LiteralSolution L d) :
    (∀ v, ‖S.reflection v‖ ≤ 1) ∧
    (traceListAverage L S.reflection).trace / (d : ℂ) = 1 := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  refine ⟨?_,?_⟩
  · intro v
    have hunit : (S.reflection v)ᴴ * S.reflection v = 1 := by
      rw [S.hermitian v,S.involution v]
    have hh := Matrix.l2_opNorm_conjTranspose_mul_self (S.reflection v)
    rw [hunit,norm_one] at hh
    nlinarith [norm_nonneg (S.reflection v)]
  · have hprod (i : Fin L.length) :
        literalProduct S.reflection (L[i.val]'i.isLt) = (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have hp := S.row_product i
      change S.reflection (L[i.val]'i.isLt).a * S.reflection (L[i.val]'i.isLt).b *
        S.reflection (L[i.val]'i.isLt).c = _ at hp
      unfold literalProduct
      rw [← mul_assoc,hp]
      cases (L[i.val]'i.isLt).rhs <;> simp [ProjectiveLegalRows.signBit]
    simp only [traceListAverage,hprod,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    have hl : (L.length : ℝ) ≠ 0 := by
      exact_mod_cast (show L.length ≠ 0 from Nat.ne_of_gt (by simpa using (Fintype.card_pos : 0 < Fintype.card (Fin L.length))))
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hl,one_smul]
    simp [Matrix.trace_one,hd.ne']


theorem all_large_trace_backend (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      ∀ {I R : Type} [DecidableEq I] [DecidableEq R] [Fintype I] [Fintype R]
        (rels : R → Word I) (W : Word I) (ν : R → ℚ)
        (hν : ∀ i, 0 < ν i) (hν₁ : ∑ i, ν i = 1)
        (hRel : ∀ i, (rels i).length ≤ 5) (hW : W.length ≤ 5)
        (L : ℕ) (x : SignedInput)
        (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
        (hValid : ∀ y ∈ x.1, ValidMass y.2)
        (_F : BackendFidelity rels W ν L x),
        (∀ row ∈ compileCompactFinal L k x, NativeFinalListGame.ValidEncodedRow row) ∧
        let out := (compileCompactFinal L k x).map decode
        ∃ N : Nonempty (Fin out.length), let _ := N
        (FiniteSeparation rels W → ∃ d, 0 < d ∧ ∃ S : Positive.LiteralSolution out d,
          ∀ v, SignedPermutation (S.reflection v)) ∧
        (MeanSeparation rels W ν δ →
          entangledValue (NativeFinalListGame.game out) ≤ (9134/10000 : ℝ) ∧
          ∀ {N : Type} [Fintype N] [Nonempty N] (O : Name → Matrix N N ℂ),
            (∀ v, ‖O v‖ ≤ 1) →
            ‖(traceListAverage out O).trace / (Fintype.card N : ℂ)‖ ≤ ε) := by
  classical
  let gap := localGap (uniformBound 5) δ / 2
  have hg : 0 < gap := div_pos (localGap_pos _ (uniformBound_positive 5) δ hδ) (by norm_num)
  obtain ⟨k₀,hk₀,hAmp⟩ := all_large_simultaneous gap ε hg hε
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
    obtain ⟨m,hm,A,hA⟩ := quotient_uniform_operator_solution_signed rels W ν f hR hMark
    exact ⟨m ^ k,Nat.pow_pos hm,Positive.serializerLiteralOperator F.copiedPositive k A,
      serializerLiteralOperator_signed F.copiedPositive k A hA⟩
  · have hSound := (local_uniform_soundness rels W ν hν hν₁ δ hδ hno 5 hRel hW).2.2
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
end HaltingLCS.NativeRevisionConsequencesTraceBackend
#print axioms HaltingLCS.NativeRevisionConsequencesTraceBackend.all_large_trace_backend

#print axioms HaltingLCS.NativeRevisionConsequencesTraceBackend.literal_solution_trace_one
