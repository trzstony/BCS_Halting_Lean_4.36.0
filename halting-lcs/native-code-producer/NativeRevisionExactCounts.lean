import GadgetCompactNames

/-! Exact output occurrence count for the common weighted-to-literal
backend. This is independent of the degree of the input presentation
and therefore reusable by the new quadratic compiler. -/
namespace HaltingLCS.NativeRevisionExactCounts

open NativeLocalTemplates NativeRowSyntax
open SortedBaseRows ExplicitCompiler NativeOrderedEmitter

def actualBaseRows (L : ℕ) (x : SignedInput) : ℕ :=
  (uniformize (originalWeightedRows (compactRows (compileSigned L x)))).toArray.size

theorem final_occurrence_count (L k : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
    (hv : ∀ y ∈ x.1, ValidMass y.2) :
    (compileCompactFinal L k x).length = (24 * actualBaseRows L x) ^ k := by
  rw [compileCompactFinal_exact L k x h hs hv, List.length_map, orderedEmit_length]
  rfl

end HaltingLCS.NativeRevisionExactCounts

#print axioms HaltingLCS.NativeRevisionExactCounts.final_occurrence_count
