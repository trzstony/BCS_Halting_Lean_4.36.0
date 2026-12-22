import NativeWeightedRename
import NativeCompactLiteralFidelity

/-! Active dense IDs can be pulled back along an injective renaming of
source letters. Inactive numeric names have no role in this pullback. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

namespace HaltingLCS.NativePackedActive

open Papers.LowTotalDegree.BCSHalting
open ExplicitCompiler WeightedRowCopy
noncomputable section

variable {X Y U V : Type} [Fintype X] [Fintype Y]
variable {D : BaseGame.Layout X U} {D' : BaseGame.Layout Y V}
variable {ν : X → Weight} {μ : Y → Weight} {rs : List (BaseRow × Weight)} {B : ℕ}
variable (F : WeightedActiveFidelity D' μ rs B)
variable (e : X ≃ Y) (f : U ↪ V)
variable (hRange : ∀ i, ∃ a, f a = F.nameAt i)

def WeightedActiveFidelity.pullbackName : Fin B ↪ U where
  toFun i := Classical.choose (hRange i)
  inj' i j h := F.nameAt.injective <|
    (Classical.choose_spec (hRange i)).symm.trans
      ((congrArg f h).trans (Classical.choose_spec (hRange j)))

theorem WeightedActiveFidelity.pullbackName_exact (i : Fin B) :
    f (F.pullbackName f hRange i) = F.nameAt i := Classical.choose_spec (hRange i)

def WeightedActiveFidelity.pullback
    (hSupport : ∀ i, (D.support i).map f = D'.support (e i))
    (hRhs : ∀ i, D.rhs i = D'.rhs (e i))
    (hMass : ∀ i, Weight.realValue (ν i) = Weight.realValue (μ (e i)))
    (hDen : ∀ i, 0 < (ν i).den) :
    WeightedActiveFidelity D ν rs B where
  rowEquiv := F.rowEquiv.trans e.symm
  nameAt := F.pullbackName f hRange
  payload i := by
    obtain ⟨a,b,c,hrow,hs⟩ := F.payload i
    have he : e (e.symm (F.rowEquiv i)) = F.rowEquiv i := e.apply_symm_apply _
    have hr := (hRhs (e.symm (F.rowEquiv i))).trans (congrArg D'.rhs he)
    refine ⟨a,b,c,hrow.trans (congrArg (fun b' => (⟨a.val,b.val,c.val,b'⟩ : BaseRow)) hr.symm), ?_⟩
    apply Finset.map_injective f
    rw [Finset.map_map]
    have hfn : (F.pullbackName f hRange).trans f = F.nameAt :=
      Function.Embedding.ext (F.pullbackName_exact f hRange)
    rw [hfn, hs]
    exact (congrArg D'.support he.symm).trans (hSupport _).symm
  width x := by rw [← Finset.card_map (f := f),hSupport]; exact F.width _
  denominator_pos := F.denominator_pos
  source_denominator_pos := hDen
  mass i := by
    have h := hMass (e.symm (F.rowEquiv i))
    rw [e.apply_symm_apply] at h
    exact (F.mass i).trans h.symm

end
end HaltingLCS.NativePackedActive

namespace HaltingLCS.NativeLocalTemplates

open Finset Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LocalWeighted HaltingLCS.NativePackedActive
open HaltingLCS.NativeOrderedEmitter
noncomputable section

section Live

variable (L : ℕ) (x : SignedInput)
variable (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L)
variable (hs : 4 * x.2.length + 3 ≤ L)
include h hs in
/-- The compact alphabet is precisely live: for every dense ID there is
an actual indexed occurrence containing it. -/
theorem nativeActiveNameAt_live (i : Fin (usedNames (compileSigned L x)).length) :
    ∃ q : GlobalRow (signedRels x) x.2,
      nativeActiveNameAt L x h hs i ∈ (LocalWeighted.layout (signedRels x) x.2).support q := by
  let rs := compileSigned L x
  let E := nativeGlobalEmbedding (signedRels x) x.2
  have hi : activeDecode rs i ∈ usedNames rs := List.get_mem (usedNames rs) i
  obtain ⟨r,hr,hm⟩ := (mem_usedNames rs (activeDecode rs i)).mp hi
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
  have hp : activeDecode rs i ∈ packetVars (rs.get j).1 := by
    rw [hj]
    exact List.mem_toFinset.mpr hm
  rw [(compileSigned_global_fidelity L x h hs j).1,
    ← nativeActiveNameAt_exact L x h hs i, Finset.mem_map] at hp
  obtain ⟨a,ha,he⟩ := hp
  refine ⟨nativeRowEquiv L x h hs j, ?_⟩
  exact (E.injective he) ▸ ha

end Live

section Encoded

open HaltingLCS.LocalWeighted.Rename

variable {A Z R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
variable (wire : A ↪ Z) (enc : Z ↪ List Bool) (z : EncodedInput Z)
variable (rels : R → EncodedWord A) (marker : EncodedWord A) (weights : R → ℚ)
variable (e : R ≃ Fin z.1.length)
variable (hRels : ∀ i, (rels i).map (signedName wire) = (z.1.get (e i)).1)
variable (hMarker : marker.map (signedName wire) = z.2)
variable (hWeights : ∀ i, weights i = ratMass (z.1.get (e i)).2)

def numericEmbedding : Z ↪ ℕ := ⟨numericName enc,numericName_inj enc⟩

def digitizeRelEquiv : R ≃ Fin (digitize enc z).1.length :=
  e.trans (finCongr (by simp [digitize]))

include hRels in
theorem signedRels_digitize (i : R) :
    (rels i).map (signedName (wire.trans (numericEmbedding enc))) =
      signedRels (digitize enc z) (digitizeRelEquiv enc z e i) := by
  calc
    _ = ((rels i).map (signedName wire)).map (digitizeLetter enc) := by
      rw [List.map_map] <;> rfl
    _ = _ := by
      rw [hRels]
      simp only [signedRels, digitize, List.get_eq_getElem, List.getElem_map,
        digitizeRelEquiv] <;> rfl

include hWeights in
theorem signedMass_digitize (i : R) :
    weights i = ratMass (signedMass (digitize enc z) (digitizeRelEquiv enc z e i)) := by
  rw [hWeights]
  simp only [signedMass, digitize, List.get_eq_getElem, List.getElem_map, digitizeRelEquiv] <;> rfl

include hMarker in
theorem marker_digitize :
    marker.map (signedName (wire.trans (numericEmbedding enc))) = (digitize enc z).2 := by
  calc
    _ = (marker.map (signedName wire)).map (digitizeLetter enc) := by
      rw [List.map_map] <;> rfl
    _ = _ := by rw [hMarker] <;> rfl

/-- The actual digitized compact list is certified against the original
semantic local layout, with the exact original row masses and order of
occurrences, even though most numeric source names are unused. -/
def nativeEncodedCompactWeightedFidelity
    (L : ℕ)
    (hLen : ∀ y ∈ (digitize enc z).1, 2 * y.1.length ≤ L)
    (hMarkLen : 4 * (digitize enc z).2.length + 3 ≤ L)
    (hValid : ∀ y ∈ (digitize enc z).1, ValidMass y.2)
    (hPos : ∀ i, 0 < weights i) :
    WeightedActiveFidelity (LocalWeighted.layout rels marker) (copyWeight rels marker weights)
      (originalWeightedRows (compactRows (compileSigned L (digitize enc z))))
      (usedNames (compileSigned L (digitize enc z))).length := by
  let d := digitize enc z
  let e' := digitizeRelEquiv enc z e
  let f := wire.trans (numericEmbedding enc)
  let ν := fun i => ratMass (signedMass d i)
  let hr := signedRels_digitize wire enc z rels e hRels
  let hw := marker_digitize wire enc z marker hMarker
  have hν (i : Fin d.1.length) : 0 < ν i := by
    obtain ⟨j,rfl⟩ := e'.surjective i
    have hm : weights j = ν (e' j) := signedMass_digitize enc z weights e hWeights j
    rw [← hm]
    exact hPos j
  let F := nativeCompactWeightedFidelity L d hLen hMarkLen hValid hν
  let q := rowEquiv f e' hr hw
  let g := HaltingLCS.LocalWeighted.Rename.globalEmbedding f e' hr hw
  have hRange (i : Fin (usedNames (compileSigned L d)).length) :
      ∃ a, g a = F.nameAt i := by
    obtain ⟨r,hm⟩ := nativeActiveNameAt_live L d hLen hMarkLen i
    obtain ⟨s,rfl⟩ := q.surjective r
    have hh : F.nameAt i ∈
        ((LocalWeighted.layout rels marker).support s).map g := by
      rw [global_support f e' hr hw]
      exact hm
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hh
    exact ⟨a,ha⟩
  refine F.pullback q g hRange (global_support f e' hr hw) (global_rhs f e' hr hw)
    (fun i => ?_) (copyWeight_den_pos rels marker weights)
  rw [copyWeight_realValue rels marker weights hPos, copyWeight_realValue _ _ ν hν]
  exact congrArg (fun v : ℚ => (v : ℝ))
    (global_mass f e' hr hw weights ν (signedMass_digitize enc z weights e hWeights) i)

end Encoded
end
end HaltingLCS.NativeLocalTemplates

#print axioms HaltingLCS.NativeLocalTemplates.nativeEncodedCompactWeightedFidelity
