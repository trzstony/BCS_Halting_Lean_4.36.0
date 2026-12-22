import PairLabels

set_option autoImplicit false
open scoped BigOperators

namespace HaltingLCS.LiteralTests

open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingGroupWitness
open HaltingLCS.DetectingSupport

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r)

def validName : Names T r hr → Prop
  | .root _ _ _ a => a ∈ V2 T
  | .binary _ => True

theorem one_mem_V2 : (1 : BinaryAlgebra (TilingGenerator T.length)) ∈ V2 T := by
  change wordElement ([] : List (TilingGenerator T.length)) ∈ V2 T
  exact word_mem_coefficients [] (by simp)

theorem actualWord_coefficients (s : ActualSeed T r hr) (l : Names T r hr × Bool)
    (hl : l ∈ wordFor T r hr s) : validName T r hr l.1 := by
  have hfirst (a : (firstLaw T).Seed) : firstCoeff T a ∈ V2 T :=
    coefficients_mono (by decide : 8 ≤ 16) ((firstLaw T).run a).property
  have hrel (a : (relLaw T).Seed) : relCoeff T a ∈ V2 T :=
    coefficients_mono (by decide : 8 ≤ 16) ((relLaw T).run a).val.property
  have hsecond (a : (firstLaw T).Seed × (firstLaw T).Seed) : secondCoeff T a ∈ V2 T :=
    (secondLaw T a).property
  have hprod (a b : (firstLaw T).Seed) : firstCoeff T a * firstCoeff T b ∈ V2 T :=
    (secondLaw T (a,b)).property
  rcases s with ⟨f, q⟩
  cases f with
  | rel =>
    simp [wordFor, actualWords, test, relWord, letter] at hl
    rw [hl]
    exact hrel q
  | table =>
    rcases q with ⟨g,h⟩ | p
    · simp [wordFor, actualWords, test, tableWord] at hl
      rcases hl with (rfl | rfl | rfl) <;> trivial
    · simp [wordFor, actualWords, test, idWord] at hl
      rcases hl with (rfl | rfl)
      · trivial
      · exact one_mem_V2 T
  | comm =>
    rcases q with ⟨p,a,b⟩
    simp [wordFor, actualWords, test, compatibleWord, MatrixGroupWords.wordComm,
      relWord, letter, HaltingGroupWitness.wordInverse] at hl
    rcases hl with (rfl | rfl | rfl | rfl)
    all_goals exact hsecond _
  | mul =>
    rcases q with ⟨p,a,b⟩
    simp [wordFor, actualWords, test, chainWord, MatrixGroupWords.wordComm,
      relWord, letter, HaltingGroupWitness.wordInverse] at hl
    rcases hl with (rfl | rfl | rfl | rfl | rfl)
    all_goals first | exact hfirst _ | exact hprod _ _
  | perm =>
    rcases q with ⟨⟨σ,p⟩,a⟩
    simp [wordFor, actualWords, test, relabelWord] at hl
    rcases hl with (rfl | rfl | rfl | rfl)
    all_goals first | exact hfirst _ | trivial

theorem occurrence_coeff_in_V2 (q : Root r hr) (s : ActualSeed T r hr)
    (v : BinaryAlgebra (TilingGenerator T.length) × Bool)
    (hv : v ∈ pairOccurrences q (wordFor T r hr s)) : v.1 ∈ V2 T := by
  unfold pairOccurrences at hv
  obtain ⟨⟨name,i⟩, hl, hp⟩ := List.mem_filterMap.mp hv
  have hc := actualWord_coefficients T r hr s (name,i) hl
  cases name with
  | binary g => simp [projectLetter] at hp
  | root j k hjk a =>
    classical
    by_cases he : (j,k) = q.val
    · simp [projectLetter, he] at hp
      rw [← hp]
      exact hc
    · simp [projectLetter, he] at hp

theorem label_coeff_in_V2 (mark : Finset (Fin T.length)) (q : Root r hr)
    (a : ↥(pairLabels r hr (T := T) mark q)) : a.val ∈ V2 T := by
  classical
  rcases Finset.mem_union.mp a.property with h | h
  · obtain ⟨s, _, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨l, hl, he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    rw [← he]
    exact occurrence_coeff_in_V2 T r hr q s l hl
  · unfold adjoinedCoeffs at h
    split at h
    · rcases Finset.mem_insert.mp h with h | h
      · rw [h]
        exact one_mem_V2 T
      · rw [Finset.mem_singleton.mp h]
        exact coefficients_mono (by decide : 8 ≤ 16) (literalMarker mark).property
    · rw [Finset.mem_singleton.mp h]
      exact one_mem_V2 T

def coefficientLabel (mark : Finset (Fin T.length)) (q : Root r hr)
    (a : ↥(pairLabels r hr (T := T) mark q)) : V2 T :=
  ⟨a.val, label_coeff_in_V2 T r hr mark q a⟩

theorem coefficientLabel_injective (mark : Finset (Fin T.length)) (q : Root r hr) :
    Function.Injective (coefficientLabel T r hr mark q) := by
  intro a b h
  exact Subtype.ext (congrArg (fun (v : V2 T) => v.val) h)

end
end HaltingLCS.LiteralTests
