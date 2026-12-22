import MachineFive
import OccurrenceMix

set_option autoImplicit false
open scoped BigOperators

namespace HaltingLCS.LiteralTests

open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingGroupWitness
open HaltingLCS.DetectingSupport

noncomputable section
variable {r : ℕ} {hr : 4 < r} {A : Type} [Ring A]

/-- Extract occurrences at one pair, retaining inverse flags and
multiplicity. The disjoint table symbols are ignored. -/
def projectLetter (q : Root r hr) (l : Name r hr A × Bool) : Option (A × Bool) := by
  classical
  exact match l with
  | (.binary _, _) => none
  | (.root i j _ a, inv) => if (i,j) = q.val then some (a, inv) else none

def pairOccurrences (q : Root r hr) (w : Word (Name r hr A)) : List (A × Bool) :=
  w.filterMap (projectLetter q)

omit [Ring A] in
theorem pairOccurrences_length (q : Root r hr) (w : Word (Name r hr A)) :
    (pairOccurrences q w).length ≤ w.length :=
  List.length_filterMap_le _ _

omit [Ring A] in
theorem pairOccurrences_self (q : Root r hr) (a b : A) :
    pairOccurrences q (compatibleWord q.val.1 q.val.2 q.val.1 q.val.2
      q.property q.property a b) = [(a,false), (b,false), (a,true), (b,true)] := by
  simp [pairOccurrences, projectLetter, compatibleWord, MatrixGroupWords.wordComm, relWord, letter,
    HaltingGroupWitness.wordInverse]

variable (T : Wang.TileSet) (r) (hr)

/-- The distinguished pair has both 1 and w, as a set so a
coinciding label isn't counted twice. All other pairs adjoin only 1. -/
def adjoinedCoeffs (mark : Finset (Fin T.length)) (q : Root r hr) :
    Finset (BinaryAlgebra (TilingGenerator T.length)) := by
  classical
  exact if q.val = (i0 r hr, .inr (.inr ())) then {1, (literalMarker mark).val} else {1}

def sampledCoeffs (q : Root r hr) : Finset (BinaryAlgebra (TilingGenerator T.length)) := by
  classical
  exact Finset.univ.biUnion fun s : ActualSeed T r hr =>
    ((pairOccurrences q (wordFor T r hr s)).map Prod.fst).toFinset

def pairLabels (mark : Finset (Fin T.length)) (q : Root r hr) :
    Finset (BinaryAlgebra (TilingGenerator T.length)) := by
  classical
  exact sampledCoeffs r hr (T := T) q ∪ adjoinedCoeffs r hr (T := T) mark q

theorem one_mem_adjoinedCoeffs (mark : Finset (Fin T.length)) (q : Root r hr) :
    1 ∈ adjoinedCoeffs r hr (T := T) mark q := by
  classical
  unfold adjoinedCoeffs
  split <;> simp

theorem adjoinedCoeffs_card (mark : Finset (Fin T.length)) (q : Root r hr) :
    (adjoinedCoeffs r hr (T := T) mark q).card ≤ 2 := by
  classical
  unfold adjoinedCoeffs
  split
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp

end
end HaltingLCS.LiteralTests
