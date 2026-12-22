import NativeGeneralLawBundle
import NativeRootAmbientBasis

/-! Install one certified native root-code model per used root. The
coefficient words, their weights, and the designated public names are
unchanged when installing that model. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting CVY.Weighted
open HaltingLCS.LiteralTests (Root)
open HaltingLCS.NativeLiteralFiveEmission
open HaltingLCS.NativeLiteralBasisBridge
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeRootMassArithmetic
open HaltingLCS.NativeRootRegistry (labelRows labels pairCode mem_registryFor mem_allPairs)
open HaltingLCS.NativeWordArrays (words)
open HaltingLCS.NativeStableRootCode (Model)

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}

def installModels (R : RowRegistry T r hr)
    (models : (q : Root r hr) → Model (codeVector (rowPairRegistry R) q)
      ((rowPairRegistry R).law q)) : PairRegistry T r hr :=
  { rowPairRegistry R with presentation := models }

theorem installModels_coordinates (R : RowRegistry T r hr)
    (models : (q : Root r hr) → Model (codeVector (rowPairRegistry R) q)
      ((rowPairRegistry R).law q))
    (q : Root r hr) (i : Fin (R.rows q).length) :
    codeVector (installModels R models) q i =
      HaltingLCS.NativeBinarySelection.rowVec (installModels R models).codeDim ((R.rows q).get i).1 :=
  rowPairRegistry_coordinates R q i

theorem installModels_rational (R : RowRegistry T r hr)
    (models : (q : Root r hr) → Model (codeVector (rowPairRegistry R) q)
      ((rowPairRegistry R).law q))
    (q : Root r hr) : HasRationalMass ((installModels R models).law q) :=
  rowPairRegistry_rational R q

theorem rowPairRegistry_law_value (R : RowRegistry T r hr)
    (q : Root r hr) (i : Fin (R.rows q).length) :
    ((rowPairRegistry R).law q i).toReal = ((value ((R.rows q).get i).2 : ℚ) : ℝ) := by
  change (rationalLaw (rowWeight R q) (rowWeight_total R q) i).toReal = _
  rw [rationalLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  · rfl
  · exact_mod_cast (R.positive q _ (List.get_mem _ i)).le

variable (T) (rs : List Row) (mark : Row)
local notation "rr" => manuscriptRank
local notation "hh" => manuscriptRank_gt
local notation "Q" => (count T,rs)
local notation "In" => (count T,mark,fromDense Q)

theorem actualRegistryRows_length (q : Root rr hh) :
    (actualRegistryRows T rs mark q).length = (labelRows (pairCode q) markerPair In).length := by
  simp only [actualRegistryRows,labelWeights,NativeRootMassArithmetic.normalize,
    integerLabels,labels,List.length_map]

attribute [local irreducible] literalBranches labelRows unsignedNumerator total adjoinedCount
  mix fromDense in
theorem actualRegistryRows_at (q : Root rr hh)
    (j : Fin (actualRegistryRows T rs mark q).length) :
    let a := (labelRows (pairCode q) markerPair In).get
      (j.cast (actualRegistryRows_length T rs mark q))
    let L := integerLabels (literalBranches Q,pairCode q,labels (pairCode q) markerPair In)
    (actualRegistryRows T rs mark q).get j =
      (a, mix (unsignedNumerator (literalBranches Q,pairCode q,a),total L,adjoinedCount L,
        HaltingLCS.NativeRootRegistry.adjoinedFlag (pairCode q) markerPair In a)) := by
  let j₀ : Fin (labelRows (pairCode q) markerPair In).length :=
    ⟨j.val, (actualRegistryRows_length T rs mark q) ▸ j.isLt⟩
  have hJ : j.cast (actualRegistryRows_length T rs mark q) = j₀ := Fin.ext rfl
  simp only [hJ]
  change (actualRegistryRows T rs mark q)[j.val]'j.isLt = _
  simp only [actualRegistryRows,labelWeights,NativeRootMassArithmetic.normalize,
    integerLabels,labels,List.getElem_map,List.get_eq_getElem,j₀]

theorem literalRootLaws_members {x : RootLaw} :
    x ∈ literalRootLaws (Q,mark) ↔
      ∃ q : Root rr hh, x = (pairCode q,actualRegistryRows T rs mark q) := by
  constructor
  · intro h
    unfold literalRootLaws at h
    obtain ⟨⟨w,l⟩,hw,rfl⟩ := List.mem_map.mp h
    unfold literalRegistry at hw
    obtain ⟨hpair,rfl⟩ := mem_registryFor.mp hw
    obtain ⟨q,rfl⟩ := mem_allPairs.mp hpair
    exact ⟨q,rfl⟩
  · rintro ⟨q,rfl⟩
    exact actualRegistryRows_mem T rs mark q

theorem literalRootLaws_key_nodup :
    ((literalRootLaws (Q,mark)).map Prod.fst).Nodup := by
  unfold literalRootLaws literalRegistry
  simp only [List.map_map,Function.comp_def]
  exact HaltingLCS.NativeRootRegistry.registryFor_distinct_pairs _ _ _

def rootsOfRegistry : Fin (literalRootLaws (Q,mark)).length ≃ Root rr hh := by
  let raw := literalRootLaws (Q,mark)
  have h (j : Fin raw.length) : ∃ q : Root rr hh,
      raw.get j = (pairCode q,actualRegistryRows T rs mark q) :=
    (literalRootLaws_members T rs mark).mp (List.get_mem _ j)
  let f (j : Fin raw.length) := (h j).choose
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j he
    apply Fin.ext
    have hN := literalRootLaws_key_nodup T rs mark
    let a : Fin (raw.map Prod.fst).length := i.cast (List.length_map _).symm
    let b : Fin (raw.map Prod.fst).length := j.cast (List.length_map _).symm
    have heq : raw.get i = raw.get j := (h i).choose_spec.trans
      ((congrArg (fun q => (pairCode q,actualRegistryRows T rs mark q)) he).trans (h j).choose_spec.symm)
    have hget : (raw.map Prod.fst).get a = (raw.map Prod.fst).get b := by
      simpa only [a,b,List.get_eq_getElem,List.getElem_map,Fin.val_cast] using congrArg Prod.fst heq
    exact congrArg (fun k : Fin (raw.map Prod.fst).length => k.val)
      ((List.Nodup.get_inj_iff hN).mp hget)
  · intro q
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp (actualRegistryRows_mem T rs mark q)
    refine ⟨j,HaltingLCS.NativeRootRegistry.pairCode_injective ?_⟩
    exact congrArg Prod.fst ((h j).choose_spec.symm.trans hj)

theorem rootsOfRegistry_at (j : Fin (literalRootLaws (Q,mark)).length) :
    (literalRootLaws (Q,mark)).get j =
      (pairCode (rootsOfRegistry T rs mark j),actualRegistryRows T rs mark (rootsOfRegistry T rs mark j)) := by
  exact ((literalRootLaws_members T rs mark).mp (List.get_mem _ j)).choose_spec

theorem actualRegistryRows_load (q : Root rr hh)
    (j : Fin (actualRegistryRows T rs mark q).length) :
    ((fromDense Q).map (fun w => rationalWeight w *
      (HaltingLCS.NativeRootRegistry.countAt (pairCode q)
        ((actualRegistryRows T rs mark q).get j).1 w.1 : ℚ))).sum ≤
      10 * value ((actualRegistryRows T rs mark q).get j).2 := by
  have hv := (allLabelsWeight_readout (Q,mark) (pairCode q)
    (mem_allPairs.mpr ⟨q,rfl⟩) (j.cast (actualRegistryRows_length T rs mark q))).1
  rw [actualRegistryRows_at]
  exact hv

theorem actualRegistryRows_mark_charge (q : Root rr hh)
    (j : Fin (actualRegistryRows T rs mark q).length)
    (h : HaltingLCS.NativeRootRegistry.adjoinedFlag (pairCode q) markerPair In
      ((actualRegistryRows T rs mark q).get j).1 = true) :
    (1/4 : ℚ) ≤ value ((actualRegistryRows T rs mark q).get j).2 := by
  have hv := (allLabelsWeight_readout (Q,mark) (pairCode q)
    (mem_allPairs.mpr ⟨q,rfl⟩) (j.cast (actualRegistryRows_length T rs mark q))).2
  rw [actualRegistryRows_at] at h ⊢
  exact hv h

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.installModels_coordinates
#print axioms HaltingLCS.NativeBasisParametricJoint.actualRegistryRows_at
#print axioms HaltingLCS.NativeBasisParametricJoint.literalRootLaws_members

#print axioms HaltingLCS.NativeBasisParametricJoint.rootsOfRegistry_at
