import NativeCVYHonestQuestion
import NativeCVYHonestState
import NativeNestedHonestTable

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 460000
set_option maxRecDepth 2000

namespace HaltingLCS.NativeCVYHonestCatalogue

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCVYHonestAnswers HaltingLCS.NativeCVYHonestState
open HaltingLCS.NativeCVYPackets HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDrawOccurrences (encOuter)
open HaltingLCS.NativeNestedHonestTable
open HaltingLCS.NativeKernelHonestTable (Raw encRaw)
open HaltingLCS.NativeLegalViewPackets (CoefficientView encCoefficientView)
open NativeKernelPaddedInterpolation (Word Words encWords)

-- The state rows are arbitrary ordered input words: in the joint code
-- they are evaluations on the full ambient V2 coordinate-dual basis.
abbrev BasisData := List Raw × List CoefficientView
def encBasisData : BasisData ↪ List Bool := encPair (encList encRaw) (encList encCoefficientView)

def stateAt (q : BasisData × Raw) : State := forBits (fromCoefficientViews (q.2,q.1.2))

def states (p : BasisData) : List State := p.1.map (fun r => stateAt (p,r))

section AssembleStates
attribute [local irreducible] forBits fromCoefficientViews

private theorem stateAt_polytime :
    ComputableInPolyTime stateAt (encPair encBasisData encRaw) encState := by
  let q := fst encBasisData encRaw
  let r := snd encBasisData encRaw
  let h := (snd (encList encRaw) (encList encCoefficientView)).comp q
  exact forBits_polytime.comp (fromCoefficientViews_polytime.comp (r.prod h))

theorem states_polytime : ComputableInPolyTime states encBasisData encStates :=
  mapWithInput (f := fun p r => stateAt (p,r)) (fst (encList encRaw) (encList encCoefficientView))
    stateAt_polytime

end AssembleStates

theorem questionsFromBasis_rows (p : BasisData) (g : Geom) (budget : ℕ) (key : Key)
    (i : Fin p.1.length) :
    (question (((g,budget),states p),key)).2.2.2.2.getD i.val [] =
      answer (forBits (fromCoefficientViews (p.1.get i,p.2)),key) := by
  have hi : i.val < (states p).length := by simp [states]
  have he := rows_exact (states p) key ⟨i.val,hi⟩
  have hs :
      (states p).get ⟨i.val,hi⟩ = forBits (fromCoefficientViews (p.1.get i,p.2)) := by
    simp [states,stateAt,List.get_eq_getElem]
  rw [hs] at he
  cases key <;> exact he

/-- The geometry used on a basis vector depends on the public layout
only, never on the bits of that vector. -/
def denseWidth (n : ℕ) (vs : List CoefficientView) : ℕ :=
  n + NativeKernelHonestTable.suffixCount n +
    (widths (vs.map NativeNestedKernelInput.innerData)).sum

theorem basisState_geometry (r : Raw) (vs : List CoefficientView) :
    (forBits (fromCoefficientViews (r,vs))).1.1 = actualGeom (denseWidth r.1 vs) := by
  change actualGeom (table (orderedInput (r,vs))).length = _
  rw [table_length]
  rfl

/-- The designated Bob key reads the corresponding original basis bit.
The two kernel layers and the CVY geometry never replace this bit with
an interpolated answer. -/
theorem basisState_designated (r : Raw) (vs : List CoefficientView) (i : ℕ) (hi : i < r.1) :
    answer (forBits (fromCoefficientViews (r,vs)),.inr (.inr (.inr i))) = [r.2.2.getD i false] := by
  change [((table (orderedInput (r,vs))).getD i false)] = _
  rw [table_get_input _ i hi]
  rfl

end HaltingLCS.NativeCVYHonestCatalogue

#print axioms HaltingLCS.NativeCVYHonestCatalogue.states_polytime
#print axioms HaltingLCS.NativeCVYHonestCatalogue.questionsFromBasis_rows
