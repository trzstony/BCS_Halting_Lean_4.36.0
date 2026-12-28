import NativeRevisionQuadraticCore
import NativeRevisionTighterTables
import NativeRevisionTighterRE

/-! Exact recognizable-language, syntax, and explicit-machine-table joins
for the actual new quadratic compiler. The mathematical uniform-gap core
is available separately without dragging the old RE recognition stack
into its initial kernel replay. All declaration names remain unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
open scoped BigOperators
namespace HaltingLCS.NativeRevisionQuadraticFinal

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeRevisionQuadraticCompiler NativeRevisionCompilerAssembly
open NativeRevisionGenericBackend NativeRevisionExactCounts NativeLocalTemplates
open NativeQuadraticEncodedFidelity NativeQuadraticAnalytic LocalWeighted
open NativeHaltingLCSSpecification (halts Decoded Correct)
open NativeRevisionTighterRuntime (Correct9134)
open NativeActualRootPackets (RawInput encRaw tiles marks halts_iff_periodic)
open NativeRowSyntax (FinalWord)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open HaltingLCS.DesignatedCorner
noncomputable section

/-- Syntax-independent specialization to the previously checked framed
explicit transition-table encoding, using one fixed interpreter. -/
theorem explicit_machine_tables :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      NativeRevisionTighterTables.CorrectTable9134
        (fixedCompiler k ∘ NativeExplicitTableHalting.rawTable) := by
  obtain ⟨k₀,h₀,H⟩ := theorem_1_revised
  exact ⟨k₀,h₀,fun k hk => NativeRevisionTighterTables.table_of_correct _ (H k hk)⟩

/-- A uniform k₀ works for every fixed recognizable language, including
the exact revised three-bit preorder syntax. -/
theorem recognizable_words :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∀ (P : List Bool → Prop), REPred P →
      ∃ f : List Bool → List FinalWord,
      ComputableInPolyTime f encBits (encList NativeRowEmitter.finalEncoding) ∧
      ∀ x, (∀ row ∈ f x, NativeFinalListGame.ValidEncodedRow row) ∧
      ∃ N : Nonempty (Fin (Decoded (f x)).length), let _ := N
        (P x → ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution (Decoded (f x)) d)) ∧
        (¬ P x → entangledValue (NativeFinalListGame.game (Decoded (f x))) ≤ (9134/10000 : ℝ)) := by
  obtain ⟨k₀,h₀,H⟩ := theorem_1_revised
  refine ⟨k₀,h₀,?_⟩
  intro k hk P hP
  obtain ⟨r,_,_,hc,hs⟩ := NativeRevisionTighterRE.binary_reduction_of_correct
    (fixedCompiler k) (H k hk) P hP
  exact ⟨fixedCompiler k ∘ r,hc,hs⟩

open NativeRevisionProgramSyntax in
theorem syntax_pairs :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      ∃ f : List Bool → List FinalWord,
      ComputableInPolyTime f encBits (encList NativeRowEmitter.finalEncoding) ∧
      (∀ p : Nat.Partrec.Code × ℕ,
        (∀ row ∈ f (pairBits p), NativeFinalListGame.ValidEncodedRow row) ∧
        ∃ N : Nonempty (Fin (Decoded (f (pairBits p))).length), let _ := N
        ((p.1.eval p.2).Dom → ∃ d, 0 < d ∧ Nonempty
          (Positive.LiteralSolution (Decoded (f (pairBits p))) d)) ∧
        (¬ (p.1.eval p.2).Dom → entangledValue
          (NativeFinalListGame.game (Decoded (f (pairBits p)))) ≤ (9134/10000 : ℝ))) ∧
      (∀ x, x ∉ Set.range pairBits →
        ∃ N : Nonempty (Fin (Decoded (f x)).length), let _ := N
        entangledValue (NativeFinalListGame.game (Decoded (f x))) ≤ (9134/10000 : ℝ)) := by
  obtain ⟨k₀,h₀,H⟩ := recognizable_words
  refine ⟨k₀,h₀,?_⟩
  intro k hk
  obtain ⟨f,hf,hs⟩ := H k hk binaryHALT binaryHALT_re
  refine ⟨f,hf,?_,?_⟩
  · intro p
    simpa only [exact_at p] using hs (pairBits p)
  · intro x hx
    obtain ⟨_,N,_,hn⟩ := hs x
    exact ⟨N,hn (malformed x hx)⟩

end
end HaltingLCS.NativeRevisionQuadraticFinal

#print axioms HaltingLCS.NativeRevisionQuadraticFinal.theorem_1_revised
#print axioms HaltingLCS.NativeRevisionQuadraticFinal.linmip_halting
#print axioms HaltingLCS.NativeRevisionQuadraticFinal.all_counts_completeness
#print axioms HaltingLCS.NativeRevisionQuadraticFinal.exact_output_count
#print axioms HaltingLCS.NativeRevisionQuadraticFinal.weighted_presentation_revised
#print axioms HaltingLCS.NativeRevisionQuadraticFinal.recognizable_words
#print axioms HaltingLCS.NativeRevisionQuadraticFinal.syntax_pairs
#print axioms HaltingLCS.NativeRevisionQuadraticFinal.explicit_machine_tables
