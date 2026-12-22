import ActualSequence
import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendTraceGerm

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.LiteralTests
open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingLCSExtendTable HaltingLCS.DetectingSupport
open SlofstraSixRows (hsDistance)
open CVYBase (Binary)

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))
variable {D : Type} [Fintype D] [DecidableEq D]

abbrev PairRepr := Root r hr → Multiplicative (Binary (Dim T)) →* unitary (Matrix D D ℂ)

def rootValue (π : PairRepr (D := D) T r hr) (q : Root r hr) (a : V2 T) :
    unitary (Matrix D D ℂ) :=
  π q (Multiplicative.ofAdd (coefficientCoordinates T a))

theorem rootValue_add (π : PairRepr (D := D) T r hr) (q : Root r hr) (a b : V2 T) :
    rootValue T r hr π q (a+b) = rootValue T r hr π q a * rootValue T r hr π q b := by
  unfold rootValue
  rw [map_add]
  exact (π q).map_mul _ _

theorem rootValue_zero (π : PairRepr (D := D) T r hr) (q : Root r hr) :
    rootValue T r hr π q 0 = 1 := by
  unfold rootValue
  rw [map_zero]
  exact (π q).map_one

def decodedName (U : JN T r hr mark → unitary (Matrix D D ℂ))
    (π : PairRepr (D := D) T r hr) (name : Names T r hr) :
    unitary (Matrix D D ℂ) := by
  classical
  exact match name with
  | .binary g => U (.inl (.inl g))
  | .root i j hij a => if ha : a ∈ V2 T then rootValue T r hr π ⟨(i,j),hij⟩ ⟨a,ha⟩ else 1

theorem decodedName_root (U : JN T r hr mark → unitary (Matrix D D ℂ))
    (π : PairRepr (D := D) T r hr) (q : Root r hr) (a : V2 T) :
    decodedName T r hr mark U π (.root q.val.1 q.val.2 q.property a.val) =
      rootValue T r hr π q a := by
  rcases q with ⟨⟨i,j⟩,hij⟩
  simp [decodedName, a.property]

theorem decodedName_public (U : JN T r hr mark → unitary (Matrix D D ℂ))
    (π : PairRepr (D := D) T r hr) :
    decodedName T r hr mark U π ∘ publicInterpret (ExactRegistry T r hr mark) =
      replacePublic T r hr mark U π := by
  funext x
  rcases x with g | ⟨q,j⟩
  · rfl
  · change decodedName T r hr mark U π
      (.root q.val.1 q.val.2 q.property ((ExactRegistry T r hr mark).label q j).val) =
      rootValue T r hr π q ((ExactRegistry T r hr mark).label q j)
    exact decodedName_root T r hr mark U π q _

theorem decoded_literal_value (U : JN T r hr mark → unitary (Matrix D D ℂ))
    (π : PairRepr (D := D) T r hr) (s : ActualSeed T r hr) :
    value (decodedName T r hr mark U π) (wordFor T r hr s) =
      value (replacePublic T r hr mark U π) (actualLiteral T r hr mark s) := by
  rw [← actualLiteral_interpret T r hr mark s, value_rename_joint, decodedName_public]

theorem decoded_marker_value (U : JN T r hr mark → unitary (Matrix D D ℂ))
    (π : PairRepr (D := D) T r hr) :
    value (decodedName T r hr mark U π) (markerWord T r hr mark) =
      replacedMarker T r hr mark π := by
  rw [← actualPublicMarker_interpret T r hr mark, value_rename_joint, decodedName_public]
  rw [replacedMarker_id]
  simp [actualPublicMarker, publicRoot, markerLabel, replacePublic, value, HaltingConjugacyWords.eval]

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.rootValue_add
#print axioms HaltingLCS.LiteralTests.decoded_literal_value
#print axioms HaltingLCS.LiteralTests.decoded_marker_value
