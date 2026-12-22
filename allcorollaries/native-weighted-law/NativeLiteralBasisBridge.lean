import NativeBasisParametricFive
import NativeRelationSamples

set_option maxHeartbeats 1700000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false

/-! Connect exact literal coefficient rows to the native-selected bases
in the basis-parametric five-family law. The transport is linear and
keeps the selected original rows and all uniform seed occurrences. -/

namespace HaltingLCS.NativeLiteralBasisBridge

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DetectingSupport HaltingLCS.LiteralTests
open HaltingLCS.NativeBasisParametricFive HaltingLCS.NativeDetectorFidelity
open HaltingLCS.NativeWordArrays HaltingLCS.NativeWordBasis HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeBinarySelection HaltingLCS.NativeRelationSamples
open Module

attribute [local irreducible] words rows

noncomputable section

variable (T : Wang.TileSet)

abbrev count := 10 + 2 * T.length
abbrev firstWidth := (words 8 (count T)).length

def firstIso : V (firstWidth T) ≃ₗ[F₂] V1 T :=
  (basis (generatorEquiv T.length) 8).equivFun.symm

def CorrectRows (rows : List Row) : Prop :=
  rows.map (fun r => ((firstIso T (rowVec (firstWidth T) r) : V1 T) : BinaryAlgebra (TilingGenerator T.length))) =
    (tilingRelators T).map wordEval

theorem range_transport (rs : List Row) (h : CorrectRows T rs) :
    (rowSpace (firstWidth T) rs).map (firstIso T).toLinearMap = HaltingLCS.LiteralTests.Rel T := by
  rw [rowSpace_eq_span_range, Submodule.map_span]
  unfold HaltingLCS.LiteralTests.Rel literalRelatorSpan
  unfold CorrectRows at h
  apply congrArg (Submodule.span F₂)
  ext x
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    have hmem : ((firstIso T (rowVec (firstWidth T) (rs.get i)) : V1 T) :
        BinaryAlgebra (TilingGenerator T.length)) ∈ (tilingRelators T).map wordEval := by
      rw [← h]
      exact List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hmem
    exact ⟨⟨p,hp⟩, Subtype.ext he⟩
  · rintro ⟨⟨p,hp⟩, rfl⟩
    have hm : wordEval p ∈ (tilingRelators T).map wordEval :=
      List.mem_map.mpr ⟨p,hp,rfl⟩
    rw [← h] at hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨_, ⟨i,rfl⟩, Subtype.ext he⟩

def relationIso (rs : List Row) (h : CorrectRows T rs) :
    rowSpace (firstWidth T) rs ≃ₗ[F₂] HaltingLCS.LiteralTests.Rel T :=
  ((firstIso T).submoduleMap (rowSpace (firstWidth T) rs)).trans
    (LinearEquiv.ofEq _ _ (range_transport T rs h))

theorem relationIso_val (rs : List Row) (h : CorrectRows T rs) (x : rowSpace (firstWidth T) rs) :
    (relationIso T rs h x : V1 T) = firstIso T x :=
  rfl

def nativeBases (rs : List Row) (hw : ∀ r ∈ rs, r.length = firstWidth T)
    (h : CorrectRows T rs) : Bases T :=
  ⟨firstWidth T, (basisRows (firstWidth T,rs)).length,
    basis (generatorEquiv T.length) 8,
    (selectedBasis (firstWidth T, rs) hw).map (relationIso T rs h)⟩

theorem nativeBases_rel_apply (rs : List Row) (hw : ∀ r ∈ rs, r.length = firstWidth T)
    (h : CorrectRows T rs) (i : Fin (basisRows (firstWidth T,rs)).length) :
    (((nativeBases T rs hw h).rel i : HaltingLCS.LiteralTests.Rel T) : V1 T) =
      firstIso T (rowVec (firstWidth T) ((basisRows (firstWidth T,rs)).get i)) := by
  change (relationIso T rs h (selectedBasis (firstWidth T, rs) hw i) : V1 T) = _
  rw [relationIso_val, selectedBasis_apply]

theorem first_occurrences (rs : List Row) (hw : ∀ r ∈ rs, r.length = firstWidth T)
    (h : CorrectRows T rs) (hd : 0 < firstWidth T) :
    ((firstRows (count T)).toList.map (interpret (nativeBases T rs hw h).first)).Perm
      (List.ofFn fun i => basisSample (nativeBases T rs hw h).first (fieldSeedAt (firstWidth T) i)) := by
  change ((rows (firstWidth T)).map (interpret (nativeBases T rs hw h).first)).Perm _
  exact sample_permutation hd (nativeBases T rs hw h).first

theorem relation_occurrences (rs : List Row) (hw : ∀ r ∈ rs, r.length = firstWidth T)
    (h : CorrectRows T rs) (hd : 0 < (basisRows (firstWidth T, rs)).length) :
    ((samples (firstWidth T, rs)).map (fun a => firstIso T (rowVec (firstWidth T) a))).Perm
      (List.ofFn fun i =>
        ((basisSample (nativeBases T rs hw h).rel (fieldSeedAt (basisRows (firstWidth T,rs)).length i) :
          HaltingLCS.LiteralTests.Rel T) : V1 T)) := by
  have hp := (samples_canonical (firstWidth T, rs) hw hd).map (firstIso T)
  simp only [List.map_map, List.map_ofFn, Function.comp_def] at hp
  convert hp using 1
  apply congrArg List.ofFn
  funext i
  rfl


end

end HaltingLCS.NativeLiteralBasisBridge

#print axioms HaltingLCS.NativeLiteralBasisBridge.range_transport
#print axioms HaltingLCS.NativeLiteralBasisBridge.nativeBases_rel_apply
#print axioms HaltingLCS.NativeLiteralBasisBridge.first_occurrences

#print axioms HaltingLCS.NativeLiteralBasisBridge.relation_occurrences
