import NativeCopiedRowFidelity
import GadgetCompactFidelity
import GadgetCompactNames

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
set_option quotPrecheck false

/-! Instantiate the copied-row fidelity with the actual weighted compact
gadget rows. The checked compact row theorem supplies active name
indices, row payloads and rational masses; the existing ordered codec
is used unchanged. -/
namespace HaltingLCS.NativeLocalTemplates

open Finset Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LocalWeighted HaltingLCS.NativePackedActive
open HaltingLCS.NativeOrderedEmitter HaltingLCS.NativeRowSyntax
open HaltingLCS.WeightedRowCopy
open HaltingLCS.ExplicitCompiler (BaseRow)
open HaltingLCS.SortedBaseRows (sortAll orderedEmit)

noncomputable section

variable (L : ℕ) (x : SignedInput)
variable (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L)
variable (hs : 4 * x.2.length + 3 ≤ L)

local notation "rs" => compileSigned L x
local notation "cr" => compactRows (compileSigned L x)
local notation "br" => originalWeightedRows (compactRows (compileSigned L x))
local notation "B" => (usedNames (compileSigned L x)).length
local notation "D" => HaltingLCS.LocalWeighted.layout (signedRels x) x.2
local notation "ν" => fun q => ratMass (signedMass x q)
local notation "w" => copyWeight (signedRels x) x.2 ν

/-- Read the decoded row and unchanged executable mass at the same list
index, rather than matching a later row by its spelled word. -/
private theorem decodedWeighted_get (i : Fin (br).length) :
    let j : Fin (cr).length := i.cast (List.length_map _)
    (br).get i = (decodeBase ((cr).get j).1,
      ⟨((cr).get j).2.1,((cr).get j).2.2⟩) := by
  let j : Fin (cr).length := i.cast (List.length_map _)
  change (originalWeightedRows cr)[i.val] =
    (decodeBase ((cr).get j).1,⟨((cr).get j).2.1,((cr).get j).2.2⟩)
  simp only [originalWeightedRows, List.getElem_map, List.get_eq_getElem]
  rfl

include h hs

/-- The gadget's weighted row theorem gives a typed active-name
certificate for each literal weighted occurrence. -/
def nativeCompactWeightedFidelity
    (hValid : ∀ y ∈ x.1, ValidMass y.2) (hPos : ∀ i, 0 < ν i) :
    WeightedActiveFidelity D w br B where
  rowEquiv := (finCongr (List.length_map _)).trans (nativeCompactRowEquiv L x h hs)
  nameAt := nativeActiveNameAt L x h hs
  payload i := by
    let j : Fin (cr).length := i.cast (List.length_map _)
    obtain ⟨a,b,c,rhs,mass,he,hSupport,hRhs,_⟩ := nativeCompactRow_fidelity L x h hs j
    refine ⟨a,b,c,?_,hSupport⟩
    have hw := congrArg Prod.fst (decodedWeighted_get L x i)
    change ((br).get i).1 = ⟨a.val,b.val,c.val,(D).rhs (nativeCompactRowEquiv L x h hs j)⟩
    exact hw.trans ((congrArg (fun p : NumRow × Weight => decodeBase p.1) he).trans
      (congrArg (fun z => (⟨a.val,b.val,c.val,z⟩ : BaseRow)) hRhs))
  width := HaltingLCS.LocalWeighted.support_card (signedRels x) x.2
  denominator_pos i := by
    let j : Fin (cr).length := i.cast (List.length_map _)
    have hv := compactRows_valid rs (compileSigned_valid L x h hs hValid)
      ((cr).get j) (List.get_mem cr j)
    have hw := congrArg Prod.snd (decodedWeighted_get L x i)
    change 0 < (((br).get i).2).den
    rw [hw]
    exact hv.1
  source_denominator_pos := copyWeight_den_pos (signedRels x) x.2 ν
  mass i := by
    let j : Fin (cr).length := i.cast (List.length_map _)
    obtain ⟨a,b,c,rhs,mass,he,hSupport,hRhs,hMass⟩ := nativeCompactRow_fidelity L x h hs j
    have hw := congrArg Prod.snd (decodedWeighted_get L x i)
    change WeightedRowCopy.Weight.realValue (((br).get i).2) =
      WeightedRowCopy.Weight.realValue (w (nativeCompactRowEquiv L x h hs j))
    rw [hw, copyWeight_realValue (signedRels x) x.2 ν hPos]
    have hRat : ratMass ((cr).get j).2 =
        rowWeightRat (signedRels x) x.2 ν (nativeCompactRowEquiv L x h hs j) := by
      rw [he,hMass]
    simpa only [WeightedRowCopy.Weight.realValue, ratMass, Rat.cast_div, Rat.cast_natCast] using
      congrArg (fun q : ℚ => (q : ℝ)) hRat

def nativeCompactCopiedActiveFidelity
    (hValid : ∀ y ∈ x.1, ValidMass y.2) (hPos : ∀ i, 0 < ν i) :
    ActiveFidelity (uniformLayout (signedRels x) x.2 ν)
      (sortAll (literalCopyArray br)) B :=
  (nativeCompactWeightedFidelity L x h hs hValid hPos).copiedActive

def nativeCompactCopiedPositiveFidelity
    (hValid : ∀ y ∈ x.1, ValidMass y.2) (hPos : ∀ i, 0 < ν i) :
    HaltingLCS.Positive.PositiveSerializerFidelity (uniformLayout (signedRels x) x.2 ν)
      (sortAll (literalCopyArray br)) B :=
  (nativeCompactWeightedFidelity L x h hs hValid hPos).copiedPositive

theorem compileCompactFinal_positive_from_operator (k : ℕ)
    (hValid : ∀ y ∈ x.1, ValidMass y.2) (hPos : ∀ i, 0 < ν i)
    (hBase : ∃ m, 0 < m ∧ Nonempty (BaseGame.OperatorSolution
      (uniformLayout (signedRels x) x.2 ν) m)) :
    let rows := orderedEmit (literalCopyArray br) k
    compileCompactFinal L k x = rows.map encodeFinal ∧
      ∃ d, 0 < d ∧ Nonempty (HaltingLCS.Positive.LiteralSolution rows d) := by
  let F := nativeCompactWeightedFidelity L x h hs hValid hPos
  let hN := uniformRowNonempty (signedRels x) x.2 ν hPos
  have hRaw : Nonempty (Fin (literalCopyArray br).size) :=
    ⟨F.copyEquiv.symm (Classical.choice hN)⟩
  exact ⟨compileCompactFinal_exact L k x h hs hValid, F.copied_positive_solution k hRaw hBase⟩

/-- At the semantic source boundary, a weighted occurrence certificate
after digitization suffices to use the same final codec and the same
active-row theorem. The source need not carry the dormant numeric names. -/
theorem compileCompactFinal_exact_with_active_fidelity {Y V : Type} [Fintype Y]
    (source : BaseGame.Layout Y V) (mass : Y → ExplicitCompiler.Weight)
    (F : WeightedActiveFidelity source mass br B)
    (hValid : ∀ y ∈ x.1, ValidMass y.2) (k : ℕ) :
    compileCompactFinal L k x = (orderedEmit (literalCopyArray br) k).map encodeFinal ∧
      Nonempty (ActiveFidelity (copied source (WeightedRowCopy.multiplicity mass))
        (sortAll (literalCopyArray br)) B) :=
  ⟨compileCompactFinal_exact L k x h hs hValid,⟨F.copiedActive⟩⟩

end
end HaltingLCS.NativeLocalTemplates

#print axioms HaltingLCS.NativeLocalTemplates.nativeCompactWeightedFidelity
#print axioms HaltingLCS.NativeLocalTemplates.nativeCompactCopiedActiveFidelity
#print axioms HaltingLCS.NativeLocalTemplates.nativeCompactCopiedPositiveFidelity
#print axioms HaltingLCS.NativeLocalTemplates.compileCompactFinal_positive_from_operator
#print axioms HaltingLCS.NativeLocalTemplates.compileCompactFinal_exact_with_active_fidelity
