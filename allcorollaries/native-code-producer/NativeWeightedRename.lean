import NativeWordRename
import HaltingLCSLocalWeightedLaw

/-! Weighted layout renaming changes only an injective source alphabet
and the index types used to enumerate input relator occurrences. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

namespace HaltingLCS.LocalWeighted.Rename

open Finset Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness
open LocalWord LocalWord.Rename
noncomputable section

variable {I J R S : Type} [DecidableEq I] [DecidableEq J]
variable (f : I ↪ J) (e : R ≃ S)

def signedName : (I × Bool) ↪ (J × Bool) where
  toFun i := (f i.1,i.2)
  inj' _ _ h := Prod.ext (f.injective (congrArg Prod.fst h)) (congrArg (fun a : J × Bool => a.2) h)

def letterName : Letter I ↪ Letter J where
  toFun := Sum.map (signedName f) id
  inj' := (signedName f).injective.sumMap Function.injective_id

@[simp] theorem letterName_j : letterName f (j I) = j J := rfl

theorem expand_name (w : Word I) :
    (expand w).map (letterName f) = expand (w.map (signedName f)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    cases b
    · change ([Sum.inl (i,false),Sum.inl (i,true)] ++ expand w).map (letterName f) =
        [.inl (f i,false),.inl (f i,true)] ++ expand (w.map (signedName f))
      rw [List.map_append, ih] <;> rfl
    · change ([Sum.inl (i,true),Sum.inl (i,false)] ++ expand w).map (letterName f) =
        [.inl (f i,true),.inl (f i,false)] ++ expand (w.map (signedName f))
      rw [List.map_append, ih] <;> rfl

theorem inverse_name (w : Word I) :
    (wordInverse w).map (signedName f) = wordInverse (w.map (signedName f)) := by
  simp only [wordInverse, List.map_reverse, List.map_map] <;> rfl

variable {rels : R → Word I} {W : Word I} {rels' : S → Word J} {W' : Word J}
variable (hr : ∀ i, (rels i).map (signedName f) = rels' (e i))
variable (hw : W.map (signedName f) = W')

include hr hw in
theorem rewritten_name (k : R ⊕ Unit) :
    (rewritten rels W k).map (letterName f) =
      rewritten rels' W' ((e.sumCongr (Equiv.refl Unit)) k) := by
  cases k with
  | inl i => exact (expand_name f _).trans (congrArg expand (hr i))
  | inr u =>
    change (expand W ++ [a I] ++ expand (wordInverse W) ++ [a I,j I]).map (letterName f) =
      expand W' ++ [a J] ++ expand (wordInverse W') ++ [a J,j J]
    simp only [List.map_append, expand_name, inverse_name, hw, List.map_cons, List.map_nil] <;> rfl

abbrev wordTag : R ⊕ Unit ≃ S ⊕ Unit := e.sumCongr (Equiv.refl Unit)
abbrev rowTag : R ⊕ Bool ≃ S ⊕ Bool := e.sumCongr (Equiv.refl Bool)

include hr hw

def rowFibreEquiv : (k : R ⊕ Bool) → localRow rels W k ≃ localRow rels' W' (rowTag e k)
  | .inl i => supportedRowEquiv (letterName f) (rewritten_name f e hr hw (.inl i))
  | .inr false => supportedRowEquiv (letterName f) (rewritten_name f e hr hw (.inr ()))
  | .inr true => Equiv.refl _

def varFibreEquiv : (k : R ⊕ Bool) → localVar rels W k ≃ localVar rels' W' (rowTag e k)
  | .inl i => supportedVarEquiv (letterName f) (rewritten_name f e hr hw (.inl i))
  | .inr false => supportedVarEquiv (letterName f) (rewritten_name f e hr hw (.inr ()))
  | .inr true => Equiv.refl _

def rowEquiv : GlobalRow rels W ≃ GlobalRow rels' W' :=
  Equiv.sigmaCongr (rowTag e) (rowFibreEquiv f e hr hw)

def scopedAuxEquiv : (Σ k : R ⊕ Unit, Aux (supportedWord (rewritten rels W k))) ≃
    (Σ k : S ⊕ Unit, Aux (supportedWord (rewritten rels' W' k))) :=
  Equiv.sigmaCongr (wordTag e) fun k =>
    supportedAuxEquiv (letterName f) (rewritten_name f e hr hw k)

def globalEmbedding : GlobalVar rels W ↪ GlobalVar rels' W' :=
  ((letterName f).sumMap (scopedAuxEquiv f e hr hw).toEmbedding).sumMap (Function.Embedding.refl _)

@[simp] theorem globalEmbedding_original (i : Letter I) :
    globalEmbedding f e hr hw (original rels W i) = original rels' W' (letterName f i) := rfl

theorem globalEmbedding_word (k : R ⊕ Unit) (v : WordVar rels W k) :
    globalEmbedding f e hr hw (wordName rels W k v) =
      wordName rels' W' (wordTag e k)
        (supportedVarEquiv (letterName f) (rewritten_name f e hr hw k) v) := by
  let w := supportedWord (rewritten rels W k)
  cases hv : readPublic w v with
  | none =>
    let a : Aux w := ⟨v,hv⟩
    let a' := supportedAuxEquiv (letterName f) (rewritten_name f e hr hw k) a
    have hv' : a'.val =
      supportedVarEquiv (letterName f) (rewritten_name f e hr hw k) v := rfl
    change globalEmbedding f e hr hw (.inl (scopedName _ k a.val)) =
      .inl (scopedName _ (wordTag e k) _)
    rw [← hv', scopedName_private, scopedName_private]
    rfl
  | some i =>
    rw [(readPublic_eq_some _ _ _).mp hv, wordName_public, supportedVarEquiv_public,
      wordName_public, globalEmbedding_original, supportedNameEquiv_val]

theorem globalEmbedding_marker (v : MarkerVar) :
    globalEmbedding f e hr hw (markerName rels W v) = markerName rels' W' v := by
  by_cases hv : v = LocalMarker.publicJ
  · subst v
    rw [markerName_public, globalEmbedding_original, letterName_j, markerName_public]
  · simp only [markerName, hv, dite_false]
    rfl

theorem globalEmbedding_local (k : R ⊕ Bool) (v : localVar rels W k) :
    globalEmbedding f e hr hw (localEmbedding rels W k v) =
      localEmbedding rels' W' (rowTag e k) (varFibreEquiv f e hr hw k v) := by
  rcases k with k | (_ | _)
  · exact globalEmbedding_word f e hr hw (.inl k) v
  · exact globalEmbedding_word f e hr hw (.inr ()) v
  · exact globalEmbedding_marker f e hr hw v

theorem fibre_support (k : R ⊕ Bool) (i : localRow rels W k) :
    ((localLayout rels W k).support i).map (varFibreEquiv f e hr hw k).toEmbedding =
      (localLayout rels' W' (rowTag e k)).support (rowFibreEquiv f e hr hw k i) := by
  rcases k with k | (_ | _)
  · exact supported_support (letterName f) (rewritten_name f e hr hw (.inl k)) i
  · exact supported_support (letterName f) (rewritten_name f e hr hw (.inr ())) i
  · exact Finset.map_refl

theorem global_support (i : GlobalRow rels W) :
    ((LocalWeighted.layout rels W).support i).map (globalEmbedding f e hr hw) =
      (LocalWeighted.layout rels' W').support (rowEquiv f e hr hw i) := by
  obtain ⟨k,i⟩ := i
  change (((localLayout rels W k).support i).map (localEmbedding rels W k)).map
    (globalEmbedding f e hr hw) =
    ((localLayout rels' W' (rowTag e k)).support (rowFibreEquiv f e hr hw k i)).map
      (localEmbedding rels' W' (rowTag e k))
  rw [← fibre_support f e hr hw, Finset.map_map, Finset.map_map]
  congr 1
  exact Function.Embedding.ext (globalEmbedding_local f e hr hw k)

theorem global_rhs (i : GlobalRow rels W) :
    (LocalWeighted.layout rels W).rhs i =
      (LocalWeighted.layout rels' W').rhs (rowEquiv f e hr hw i) := by
  rcases i with ⟨k | (_ | _), i⟩
  · change (LocalWord.layout _).rhs i = (LocalWord.layout _).rhs _
    rw [LocalWord.row_rhs, LocalWord.row_rhs]
  · change (LocalWord.layout _).rhs i = (LocalWord.layout _).rhs _
    rw [LocalWord.row_rhs, LocalWord.row_rhs]
  · rfl

variable [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]

theorem global_mass (ν : R → ℚ) (μ : S → ℚ) (hMass : ∀ i, ν i = μ (e i))
    (i : GlobalRow rels W) :
    rowWeightRat rels W ν i = rowWeightRat rels' W' μ (rowEquiv f e hr hw i) := by
  obtain ⟨k,i⟩ := i
  change systemWeightRat ν k / (Fintype.card (localRow rels W k) : ℚ) =
    systemWeightRat μ (rowTag e k) / (Fintype.card (localRow rels' W' (rowTag e k)) : ℚ)
  rw [Fintype.card_congr (rowFibreEquiv f e hr hw k)]
  cases k with
  | inl k => simp [rowTag, systemWeightRat, hMass]
  | inr b => rfl

end
end HaltingLCS.LocalWeighted.Rename

#print axioms HaltingLCS.LocalWeighted.Rename.global_support
#print axioms HaltingLCS.LocalWeighted.Rename.global_rhs
#print axioms HaltingLCS.LocalWeighted.Rename.global_mass
