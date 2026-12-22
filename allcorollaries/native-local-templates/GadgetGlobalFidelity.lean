import GadgetFibreFidelity

/-! Bridge the exact occurrence-indexed weighted native gadget output to the
literal global local-system layout. The single numeric name embedding shares
only the original names and the designated public marker. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace HaltingLCS.NativeLocalTemplates

open Finset Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (Word Letter)
open HaltingLCS.LocalWord HaltingLCS.LocalWeighted

noncomputable section

variable {m : ℕ} (rels : Fin m → Word ℕ) (W : Word ℕ)

def nativeGlobalCode : GlobalVar rels W → ℕ
  | .inl (.inl l) => publicCode l
  | .inl (.inr ⟨k,v⟩) => fibreCode (rewritten rels W k) (scopeId k) v.val
  | .inr v => markerCode (markerSlot v.val)

private theorem nativeGlobalCode_private (k : Fin m ⊕ Unit)
    (v : Aux (supportedWord (rewritten rels W k))) :
    nativeGlobalCode rels W (.inl (.inr ⟨k,v⟩)) =
      privateCode (scopeId k) (wordSlot (wordPattern (rewritten rels W k))
        ((wordNumericVarEquiv (rewritten rels W k)).symm v.val)) :=
  fibreCode_private _ _ _ v.property

theorem nativeGlobalCode_inj : Function.Injective (nativeGlobalCode rels W) := by
  rintro ((a|⟨i,a⟩)|a) ((b|⟨j,b⟩)|b) h
  · exact congrArg (fun x => Sum.inl (Sum.inl x)) (publicCode_injective h)
  · rw [nativeGlobalCode_private] at h
    exact (public_ne_private _ _ _ h).elim
  · exact (public_ne_marker _ _ h).elim
  · rw [nativeGlobalCode_private] at h
    exact (public_ne_private _ _ _ h.symm).elim
  · have hh := h
    rw [nativeGlobalCode_private, nativeGlobalCode_private] at hh
    have hij := scopeId_inj (privateCode_iff.mp hh).1
    subst j
    have hab : a.val = b.val := (fibreCode (rewritten rels W i) (scopeId i)).injective h
    cases Subtype.ext hab
    rfl
  · rw [nativeGlobalCode_private] at h
    exact (private_ne_marker _ _ _ h).elim
  · exact (public_ne_marker _ _ h.symm).elim
  · rw [nativeGlobalCode_private] at h
    exact (private_ne_marker _ _ _ h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (markerSlot_inj (markerCode_injective h)))

def nativeGlobalEmbedding : GlobalVar rels W ↪ ℕ :=
  ⟨nativeGlobalCode rels W, nativeGlobalCode_inj rels W⟩

theorem nativeGlobalCode_wordName (k : Fin m ⊕ Unit) (v : WordVar rels W k) :
    nativeGlobalCode rels W (wordName rels W k v) =
      fibreCode (rewritten rels W k) (scopeId k) v := by
  cases hv : readPublic (supportedWord (rewritten rels W k)) v with
  | none =>
    unfold wordName
    rw [scopedName_private _ _ ⟨v,hv⟩]
    rfl
  | some i =>
    rw [(readPublic_eq_some _ _ _).mp hv, wordName_public, fibreCode_public]
    rfl

theorem nativeGlobalCode_markerName (v : MarkerVar) :
    nativeGlobalCode rels W (markerName rels W v) = markerRenderName v := by
  by_cases h : v = LocalMarker.publicJ
  · subst v
    rw [markerName_public]
    simp [original, nativeGlobalCode, markerRenderName]
  · simp [markerName, markerRenderName, h, nativeGlobalCode]

theorem nativeGlobalCode_marker_iff (v : MarkerVar) :
    nativeGlobalCode rels W (markerName rels W v) = publicCode (HaltingGroupWitness.j ℕ) ↔
      v = LocalMarker.publicJ := by
  rw [nativeGlobalCode_markerName]
  by_cases h : v = LocalMarker.publicJ
  · simp [h, markerRenderName]
  · simpa [h, markerRenderName] using (public_ne_marker (HaltingGroupWitness.j ℕ) (markerSlot v)).symm

variable {A : Type} {T : A → Type}

def Enumeration.dependent (s : Enumeration A) (e : ∀ a, Enumeration (T a)) :
    Enumeration (Σ a, T a) where
  list := s.list.sigma (fun a => (e a).list)
  nodup := s.nodup.sigma (fun a => (e a).nodup)
  covers x := by
    rcases x with ⟨a,j⟩
    exact List.mem_flatMap.mpr ⟨a,s.covers a,List.mem_map.mpr ⟨j,(e a).covers j,rfl⟩⟩

theorem List_zipIdx_eq_finRange {B : Type} (l : List B) :
    l.zipIdx = (List.finRange l.length).map (fun i => (l.get i,i.val)) := by
  apply List.ext_getElem
  · simp
  · intro j hj ht
    rw [List.getElem_zipIdx, List.getElem_map]
    simp

def nativeScopeOrder (m : ℕ) : Enumeration (Fin m ⊕ Bool) :=
  (Enumeration.fin m).sum Enumeration.bool

def nativeWordOrder (q : List (Letter ℕ)) :
    Enumeration (LRow (Names q) (supportedWord q).length) :=
  (supportedRows (wordPattern q)).map (wordNumericRowEquiv q)

def nativeLocalOrder : (s : Fin m ⊕ Bool) → Enumeration (localRow rels W s)
  | .inl k => nativeWordOrder (rewritten rels W (.inl k))
  | .inr false => nativeWordOrder (rewritten rels W (.inr ()))
  | .inr true => markerRows

def nativeRowOrder : Enumeration (GlobalRow rels W) :=
  (nativeScopeOrder m).dependent (nativeLocalOrder rels W)

abbrev WordFibreRow (q : List (Letter ℕ)) := LRow (Names q) (supportedWord q).length

def nativeWordPayload (q : List (Letter ℕ)) (s d : ℕ) (mass : Weight)
    (r : WordFibreRow q) : NumRow × Weight :=
  (renderRow (s,rawWord q,mass)
    (templateRow (wordPattern q) ((wordNumericRowEquiv q).symm r)),
    (mass.1, mass.2 * (d * (templateRows (wordPattern q)).length)))

def nativeMarkerPayload (r : MarkerRow) : NumRow × Weight :=
  (packetMap markerRenderName (markerPacket r), (1, 4 * markerRows.list.length))

def nativeRowPayload (mass : Fin m → Weight) : GlobalRow rels W → NumRow × Weight
  | ⟨.inl k,r⟩ => nativeWordPayload (rewritten rels W (.inl k)) k.val 2 (mass k) r
  | ⟨.inr false,r⟩ => nativeWordPayload (rewritten rels W (.inr ())) m 4 (1,1) r
  | ⟨.inr true,r⟩ => nativeMarkerPayload r

theorem nativeWordPayload_list (q : List (Letter ℕ)) (s d : ℕ) (mass : Weight) :
    (nativeWordOrder q).list.map (nativeWordPayload q s d mass) =
      renderWeighted d (templateRows (wordPattern q)) (s,rawWord q,mass) := by
  simp [nativeWordOrder, Enumeration.map, templateRows, renderWeighted, nativeWordPayload,
    List.map_map, Function.comp_def]

theorem nativeRowPayload_list (mass : Fin m → Weight) :
    (nativeRowOrder rels W).list.map (nativeRowPayload rels W mass) =
      (((List.finRange m).flatMap fun k =>
        renderWeighted 2 (templateRows (wordPattern (rewritten rels W (.inl k))))
          (k.val,rawWord (rewritten rels W (.inl k)),mass k)) ++
      renderWeighted 4 (templateRows (wordPattern (rewritten rels W (.inr ()))))
        (m,rawWord (rewritten rels W (.inr ())), (1,1))) ++ markerWeighted := by
  simp [nativeRowOrder, Enumeration.dependent, nativeScopeOrder, Enumeration.sum,
    Enumeration.fin, Enumeration.bool, List.sigma, List.flatMap_append, List.flatMap_map,
    List.map_flatMap, List.map_map, Function.comp_def, nativeLocalOrder, nativeRowPayload,
    markerWeighted, nativeMarkerPayload, List.append_assoc]
  have ho :
      (List.finRange m).flatMap (fun k =>
        List.map (fun x => nativeWordPayload (rewritten rels W (.inl k)) k.val 2 (mass k) x)
          (nativeWordOrder (rewritten rels W (.inl k))).list) =
      (List.finRange m).flatMap (fun k =>
        renderWeighted 2 (templateRows (wordPattern (rewritten rels W (.inl k))))
          (k.val,rawWord (rewritten rels W (.inl k)),mass k)) := by
    apply List.flatMap_congr
    intro k _
    exact nativeWordPayload_list _ _ _ _
  have hh := nativeWordPayload_list (rewritten rels W (.inr ())) m 4 (1,1)
  exact congrArg₂ List.append ho (congrArg (fun l => l ++ markerWeighted) hh)


def signedRels (x : SignedInput) (k : Fin x.1.length) : Word ℕ := (x.1.get k).1

def signedMass (x : SignedInput) (k : Fin x.1.length) : Weight := (x.1.get k).2

theorem nativeOutput_exact (L : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L) :
    compileSigned L x = (nativeRowOrder (signedRels x) x.2).list.map
      (nativeRowPayload (signedRels x) x.2 (signedMass x)) := by
  rw [compileSigned_occurrences L x h hs, nativeRowPayload_list]
  unfold splitInput
  simp only [List.zipIdx_map, List.flatMap_map]
  rw [List_zipIdx_eq_finRange, List.flatMap_map, specialWord_exact (signedRels x) x.2]
  congr 2
  apply List.flatMap_congr
  intro i hi
  change renderWeighted 2 (templateRows (equalityPattern (splitWord (x.1.get i).1)))
    (i.val, splitWord (x.1.get i).1, (x.1.get i).2) = _
  rw [splitWord_exact]
  rfl

theorem nativeWordPayload_support (q : List (Letter ℕ)) (s d : ℕ) (mass : Weight)
    (r : WordFibreRow q) :
    packetVars (nativeWordPayload q s d mass r).1 =
      ((LocalWord.layout (supportedWord q)).support r).map (fibreCode q s) := by
  simpa only [nativeWordPayload, Equiv.apply_symm_apply] using
    render_actual_fibre_support q s mass ((wordNumericRowEquiv q).symm r)

theorem nativeWordPayload_rhs (q : List (Letter ℕ)) (s d : ℕ) (mass : Weight)
    (r : WordFibreRow q) :
    (nativeWordPayload q s d mass r).1.2.2.2 = (LocalWord.layout (supportedWord q)).rhs r := by
  simpa only [nativeWordPayload, Equiv.apply_symm_apply] using
    render_actual_fibre_rhs q s mass ((wordNumericRowEquiv q).symm r)

private theorem nativeWordPayload_mass (q : List (Letter ℕ)) (s d : ℕ) (mass : Weight)
    (r : WordFibreRow q) :
    ratMass (nativeWordPayload q s d mass r).2 = (ratMass mass / d) / Fintype.card (WordFibreRow q) := by
  rw [nativeWordPayload, ratMass_rescale, template_count, Fintype.card_congr (wordNumericRowEquiv q)]

theorem nativeRowPayload_support (mass : Fin m → Weight) (r : GlobalRow rels W) :
    packetVars (nativeRowPayload rels W mass r).1 =
      ((layout rels W).support r).map (nativeGlobalEmbedding rels W) := by
  rcases r with ⟨k|(_|_),r⟩
  · change WordFibreRow (rewritten rels W (.inl k)) at r
    change packetVars (nativeWordPayload (rewritten rels W (.inl k)) k.val 2 (mass k) r).1 = _
    rw [nativeWordPayload_support]
    let e : WordVar rels W (.inl k) ↪ GlobalVar rels W :=
      ⟨wordName rels W (.inl k),wordName_injective rels W (.inl k)⟩
    change _ = (((LocalWord.layout _).support r).map e).map (nativeGlobalEmbedding rels W)
    rw [Finset.map_map]
    congr 1
    ext v
    exact (nativeGlobalCode_wordName rels W (.inl k) v).symm
  · change WordFibreRow (rewritten rels W (.inr ())) at r
    change packetVars (nativeWordPayload (rewritten rels W (.inr ())) m 4 (1,1) r).1 = _
    rw [nativeWordPayload_support]
    let e : WordVar rels W (.inr ()) ↪ GlobalVar rels W :=
      ⟨wordName rels W (.inr ()),wordName_injective rels W (.inr ())⟩
    change _ = (((LocalWord.layout _).support r).map e).map (nativeGlobalEmbedding rels W)
    rw [Finset.map_map]
    congr 1
    ext v
    exact (nativeGlobalCode_wordName rels W (.inr ()) v).symm
  · change MarkerRow at r
    let e : MarkerVar ↪ GlobalVar rels W := ⟨markerName rels W,markerName_injective rels W⟩
    have hf : markerRenderName = ⇑(e.trans (nativeGlobalEmbedding rels W)) :=
      funext (fun v => (nativeGlobalCode_markerName rels W v).symm)
    change packetVars (packetMap markerRenderName (markerPacket r)) =
      ((LocalMarker.layout.support r).map e).map (nativeGlobalEmbedding rels W)
    rw [hf, packetMap_vars, markerPacket_support, Finset.map_map]

theorem nativeRowPayload_rhs (mass : Fin m → Weight) (r : GlobalRow rels W) :
    (nativeRowPayload rels W mass r).1.2.2.2 = (layout rels W).rhs r := by
  rcases r with ⟨k|(_|_),r⟩
  · exact nativeWordPayload_rhs _ _ _ _ _
  · exact nativeWordPayload_rhs _ _ _ _ _
  · exact markerPacket_rhs r

theorem nativeRowPayload_mass (mass : Fin m → Weight) (r : GlobalRow rels W) :
    ratMass (nativeRowPayload rels W mass r).2 =
      rowWeightRat rels W (fun k => ratMass (mass k)) r := by
  rcases r with ⟨k|(_|_),r⟩
  · exact nativeWordPayload_mass _ _ _ _ _
  · change WordFibreRow (rewritten rels W (.inr ())) at r
    change ratMass (nativeWordPayload _ m 4 (1,1) r).2 =
      (1/4 : ℚ) / Fintype.card (WordFibreRow (rewritten rels W (.inr ())))
    rw [nativeWordPayload_mass]
    norm_num [ratMass]
  · change ratMass (1, 4 * markerRows.list.length) =
      (1/4 : ℚ) / Fintype.card MarkerRow
    have h := ratMass_rescale (1,1) 4 markerRows.list.length
    change ratMass (1, 1 * (4 * markerRows.list.length)) =
      (ratMass (1,1) / (4 : ℕ)) / markerRows.list.length at h
    rw [one_mul] at h
    rw [← markerRows.length_eq_card]
    norm_num [ratMass] at h ⊢
    exact h


def nativeRowEquiv (L : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L) :
    Fin (compileSigned L x).length ≃ GlobalRow (signedRels x) x.2 :=
  (finCongr (by rw [nativeOutput_exact L x h hs, List.length_map])).trans
    (nativeRowOrder (signedRels x) x.2).equiv

theorem nativeRowEquiv_get (L : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
    (i : Fin (compileSigned L x).length) :
    (compileSigned L x).get i =
      nativeRowPayload (signedRels x) x.2 (signedMass x) (nativeRowEquiv L x h hs i) := by
  have he := nativeOutput_exact L x h hs
  have hl : (compileSigned L x).length = (nativeRowOrder (signedRels x) x.2).list.length :=
    (congrArg List.length he).trans (List.length_map _)
  have hi : i.val < (nativeRowOrder (signedRels x) x.2).list.length :=
    i.isLt.trans_le hl.le
  have hv := congrArg (fun l : WeightedRows => l[i.val]?) he
  rw [List.getElem?_eq_getElem i.isLt, List.getElem?_map, List.getElem?_eq_getElem hi] at hv
  exact Option.some.inj hv

theorem compileSigned_global_fidelity (L : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
    (i : Fin (compileSigned L x).length) :
    let r := nativeRowEquiv L x h hs i
    let q := (compileSigned L x).get i
    packetVars q.1 = ((layout (signedRels x) x.2).support r).map
      (nativeGlobalEmbedding (signedRels x) x.2) ∧
    q.1.2.2.2 = (layout (signedRels x) x.2).rhs r ∧
    ratMass q.2 = rowWeightRat (signedRels x) x.2 (fun k => ratMass (signedMass x k)) r := by
  dsimp only
  rw [nativeRowEquiv_get L x h hs i]
  exact ⟨nativeRowPayload_support _ _ _ _, nativeRowPayload_rhs _ _ _ _,
    nativeRowPayload_mass _ _ _ _⟩


theorem compileSigned_width_three (L : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
    (i : Fin (compileSigned L x).length) :
    (packetVars ((compileSigned L x).get i).1).card = 3 := by
  rw [(compileSigned_global_fidelity L x h hs i).1, Finset.card_map]
  exact LocalWeighted.support_card _ _ _

end
end HaltingLCS.NativeLocalTemplates

#print axioms HaltingLCS.NativeLocalTemplates.nativeGlobalCode_inj
#print axioms HaltingLCS.NativeLocalTemplates.nativeGlobalCode_marker_iff
#print axioms HaltingLCS.NativeLocalTemplates.nativeOutput_exact
#print axioms HaltingLCS.NativeLocalTemplates.compileSigned_global_fidelity
#print axioms HaltingLCS.NativeLocalTemplates.compileSigned_width_three
