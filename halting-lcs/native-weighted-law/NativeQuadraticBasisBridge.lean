import NativeQuadraticAnalyticGates
import NativeQuadraticLabels
import NativeQuadraticWire
import NativeRelationSamples

set_option maxHeartbeats 1700000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false

/-! Connect exact literal coefficient rows to the native-selected bases
in the basis-parametric five-family law. The transport is linear and
keeps the selected original rows and all uniform seed occurrences. -/

namespace HaltingLCS.NativeQuadraticBasisBridge

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DetectingSupport HaltingLCS.LiteralTests
open HaltingLCS.NativeQuadraticAnalytic HaltingLCS.NativeDetectorFidelity
open HaltingLCS.NativeQuadratic
open HaltingLCS.NativeQuadraticDense (tileEquiv alphabetSize)
open HaltingLCS.NativeWordArrays HaltingLCS.NativeWordBasis HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeBinarySelection HaltingLCS.NativeRelationSamples
open Module

attribute [local irreducible] words rows

noncomputable section

variable (T : Wang.TileSet)

abbrev count := alphabetSize T.length
abbrev firstWidth := (words 2 (count T)).length

def firstIso : V (firstWidth T) ≃ₗ[F₂] V1 (A T) :=
  (basis (tileEquiv T.length) 2).equivFun.symm

def CorrectRows (rows : List Row) : Prop :=
  rows.map (fun r => ((firstIso T (rowVec (firstWidth T) r) : V1 (A T)) : BinaryAlgebra (A T))) =
    (NativeQuadratic.relators T).map wordEval

theorem range_transport (rs : List Row) (h : CorrectRows T rs) :
    (rowSpace (firstWidth T) rs).map (firstIso T).toLinearMap = actualRel T := by
  rw [rowSpace_eq_span_range, Submodule.map_span]
  unfold actualRel
  unfold CorrectRows at h
  apply congrArg (Submodule.span F₂)
  ext x
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    have hmem : ((firstIso T (rowVec (firstWidth T) (rs.get i)) : V1 (A T)) :
        BinaryAlgebra (A T)) ∈ (NativeQuadratic.relators T).map wordEval := by
      rw [← h]
      exact List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hmem
    exact ⟨⟨p,hp⟩, Subtype.ext he⟩
  · rintro ⟨⟨p,hp⟩, rfl⟩
    have hm : wordEval p ∈ (NativeQuadratic.relators T).map wordEval :=
      List.mem_map.mpr ⟨p,hp,rfl⟩
    rw [← h] at hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨_, ⟨i,rfl⟩, Subtype.ext he⟩

def relationIso (rs : List Row) (h : CorrectRows T rs) :
    rowSpace (firstWidth T) rs ≃ₗ[F₂] actualRel T :=
  ((firstIso T).submoduleMap (rowSpace (firstWidth T) rs)).trans
    (LinearEquiv.ofEq _ _ (range_transport T rs h))

theorem relationIso_val (rs : List Row) (h : CorrectRows T rs) (x : rowSpace (firstWidth T) rs) :
    (relationIso T rs h x : V1 (A T)) = firstIso T x :=
  rfl

def nativeBases (rs : List Row) (hw : ∀ r ∈ rs, r.length = firstWidth T)
    (h : CorrectRows T rs) : Bases (A T) (actualRel T) :=
  ⟨firstWidth T, (basisRows (firstWidth T,rs)).length,
    (words 4 (count T)).length, basis (tileEquiv T.length) 2,
    (selectedBasis (firstWidth T, rs) hw).map (relationIso T rs h),
    basis (tileEquiv T.length) 4⟩

theorem nativeBases_rel_apply (rs : List Row) (hw : ∀ r ∈ rs, r.length = firstWidth T)
    (h : CorrectRows T rs) (i : Fin (basisRows (firstWidth T,rs)).length) :
    (((nativeBases T rs hw h).rel i : actualRel T) : V1 (A T)) =
      firstIso T (rowVec (firstWidth T) ((basisRows (firstWidth T,rs)).get i)) := by
  change (relationIso T rs h (selectedBasis (firstWidth T, rs) hw i) : V1 (A T)) = _
  rw [relationIso_val, selectedBasis_apply]

theorem first_occurrences (rs : List Row) (hw : ∀ r ∈ rs, r.length = firstWidth T)
    (h : CorrectRows T rs) (hd : 0 < firstWidth T) :
    ((NativeQuadraticWire.first (count T)).map (interpret (nativeBases T rs hw h).first)).Perm
      (List.ofFn fun i => basisSample (nativeBases T rs hw h).first (fieldSeedAt (firstWidth T) i)) := by
  change ((rows (firstWidth T)).map (interpret (nativeBases T rs hw h).first)).Perm _
  exact sample_permutation hd (nativeBases T rs hw h).first

theorem relation_occurrences (rs : List Row) (hw : ∀ r ∈ rs, r.length = firstWidth T)
    (h : CorrectRows T rs) (hd : 0 < (basisRows (firstWidth T, rs)).length) :
    ((samples (firstWidth T, rs)).map (fun a => firstIso T (rowVec (firstWidth T) a))).Perm
      (List.ofFn fun i =>
        ((basisSample (nativeBases T rs hw h).rel (fieldSeedAt (basisRows (firstWidth T,rs)).length i) :
          actualRel T) : V1 (A T))) := by
  have hp := (samples_canonical (firstWidth T, rs) hw hd).map (firstIso T)
  simp only [List.map_map, List.map_ofFn, Function.comp_def] at hp
  convert hp using 1
  apply congrArg List.ofFn
  funext i
  rfl


end

end HaltingLCS.NativeQuadraticBasisBridge

#print axioms HaltingLCS.NativeQuadraticBasisBridge.range_transport
#print axioms HaltingLCS.NativeQuadraticBasisBridge.nativeBases_rel_apply
#print axioms HaltingLCS.NativeQuadraticBasisBridge.first_occurrences

#print axioms HaltingLCS.NativeQuadraticBasisBridge.relation_occurrences
