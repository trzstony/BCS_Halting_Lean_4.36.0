import GadgetBitTime

/-! The compiler's fixed library is generated from the actual checked local
layouts. A key is a bounded list of positions, with duplicates left intact. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeLocalTemplates

open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (Word Letter)
open HaltingLCS.LocalWord HaltingLCS.LocalWeighted
open BaseGame BaseSlofstraCompiler
open Turing.MultiTapeTM ComputableInPolyTime

def wordKey : List ℕ → ℕ
  | [] => 0
  | i :: w => Nat.pair i (wordKey w) + 1

theorem wordKey_inj : Function.Injective wordKey := by
  intro w v h
  induction w generalizing v with
  | nil => cases v <;> simp [wordKey] at *
  | cons i w ih =>
    cases v with
    | nil => simp [wordKey] at h
    | cons j v =>
      simp only [wordKey, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      rw [h.1, ih h.2]

def patterns (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => [] :: (List.range n).flatMap fun i => (patterns n k).map (i :: ·)

theorem mem_patterns {n L : ℕ} {w : List ℕ}
    (hLen : w.length ≤ L) (hRange : ∀ i ∈ w, i < n) : w ∈ patterns n L := by
  induction L generalizing w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hLen)
    simp [hw, patterns]
  | succ L ih =>
    cases w with
    | nil => simp [patterns]
    | cons i w =>
      simp only [patterns, List.mem_cons, List.cons_ne_nil, false_or]
      exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (hRange i (by simp)),
        List.mem_map.mpr ⟨w, ih (by simpa using hLen)
          (fun j hj => hRange j (by simp [hj])), rfl⟩⟩

def templateRef (p : List ℕ) (v : LVar (Names p) (supportedWord p).length) : Ref :=
  match readPublic (supportedWord p) v with
  | .some x => .inl x.val
  | .none => .inr (wordSlot p v)

def templateRow (p : List ℕ) (r : LRow (Names p) (supportedWord p).length) : Packet Ref :=
  packetMap (templateRef p) (wordPacket (supportedWord p) r)

def templateRows (p : List ℕ) : List (Packet Ref) :=
  (supportedRows p).list.map (templateRow p)

def fixedLibrary (L : ℕ) : List (ℕ × List (Packet Ref)) :=
  (patterns L L).map fun p => (wordKey p, templateRows p)

private theorem evalLibrary_exact (p : List ℕ) (lp : List (List ℕ)) (hp : p ∈ lp) :
    evalLibrary (lp.map fun p => (wordKey p, templateRows p)) (wordKey p) = templateRows p := by
  induction lp with
  | nil => simp at hp
  | cons q lp ih =>
    by_cases h : q = p
    · simp [h, evalLibrary]
    · simp only [List.mem_cons, Ne.symm h, false_or] at hp
      have hn : wordKey q ≠ wordKey p := fun hq => h (wordKey_inj hq)
      simpa only [List.map_cons, evalLibrary, hn, ite_false] using ih hp

theorem fixedLibrary_exact (p : List ℕ) (L : ℕ) (hLen : p.length ≤ L)
    (hRange : ∀ i ∈ p, i < L) :
    evalLibrary (fixedLibrary L) (wordKey p) = templateRows p :=
  evalLibrary_exact p _ (mem_patterns hLen hRange)

def templateEmbedding (p : List ℕ) (x : ScopeInput)
    (hinj : ∀ i j, i ∈ p → j ∈ p → x.2.1.getD i 0 = x.2.1.getD j 0 → i = j) :
    LVar (Names p) (supportedWord p).length ↪ ℕ where
  toFun v := renderName x (templateRef p v)
  inj' := by
    intro u v h
    cases hu : readPublic (supportedWord p) u with
    | none =>
      cases hv : readPublic (supportedWord p) v with
      | none =>
        simp only [templateRef, hu, hv, renderName, privateCode_iff, true_and] at h
        exact wordSlot_inj p h
      | some j =>
        simp only [templateRef, hu, hv, renderName, privateCode, Nat.pair_eq_pair] at h
        exact (by omega : False).elim
    | some i =>
      cases hv : readPublic (supportedWord p) v with
      | none =>
        simp only [templateRef, hu, hv, renderName, privateCode, Nat.pair_eq_pair] at h
        exact (by omega : False).elim
      | some j =>
        simp only [templateRef, hu, hv, renderName, Nat.pair_eq_pair, true_and] at h
        have hij : i = j := Subtype.ext (hinj _ _ (List.mem_toFinset.mp i.property)
          (List.mem_toFinset.mp j.property) h)
        exact ((readPublic_eq_some _ _ _).mp hu).trans
          ((congrArg (publicName _) hij).trans ((readPublic_eq_some _ _ _).mp hv).symm)

theorem render_template_support (p : List ℕ) (x : ScopeInput)
    (hinj : ∀ i j, i ∈ p → j ∈ p → x.2.1.getD i 0 = x.2.1.getD j 0 → i = j)
    (r : LRow (Names p) (supportedWord p).length) :
    packetVars (renderRow x (templateRow p r)) =
      ((LocalWord.layout (supportedWord p)).support r).map (templateEmbedding p x hinj) := by
  change packetVars (packetMap (templateEmbedding p x hinj) (wordPacket (supportedWord p) r)) = _
  rw [packetMap_vars, wordPacket_support]

theorem render_template_rhs (p : List ℕ) (x : ScopeInput)
    (r : LRow (Names p) (supportedWord p).length) :
    (renderRow x (templateRow p r)).2.2.2 = (LocalWord.layout (supportedWord p)).rhs r :=
  wordPacket_rhs _ r

theorem rendered_count (p : List ℕ) (x : ScopeInput) (d : ℕ) :
    (renderWeighted d (templateRows p) x).length = (supportedRows p).list.length := by
  simp [renderWeighted, templateRows]

def markerRenderName (v : MarkerVar) : ℕ :=
  if v = LocalMarker.publicJ then publicCode (HaltingGroupWitness.j ℕ) else markerCode (markerSlot v)

theorem markerRender_exact {m : ℕ} (rels : Fin m → Word ℕ) (W : Word ℕ) (v : MarkerVar) :
    markerRenderName v = globalCode rels W (markerName rels W v) := by
  by_cases h : v = LocalMarker.publicJ
  · subst v
    exact (globalCode_marker_public rels W).symm
  · simp [markerRenderName, markerName, h, globalCode]

def markerWeighted : WeightedRows :=
  markerRows.list.map fun r => (packetMap markerRenderName (markerPacket r), (1, 4 * markerRows.list.length))

theorem markerWeighted_count : markerWeighted.length = 75 := by
  simp [markerWeighted, markerRows_count]

theorem marker_rendered_support {m : ℕ} (rels : Fin m → Word ℕ) (W : Word ℕ) (r : MarkerRow) :
    packetVars (packetMap markerRenderName (markerPacket r)) =
      ((LocalWeighted.layout rels W).support ⟨.inr true, r⟩).map (globalEmbedding rels W) := by
  have hFun : markerRenderName = fun v => globalCode rels W (markerName rels W v) :=
    funext (markerRender_exact rels W)
  rw [hFun]
  let e : MarkerVar ↪ GlobalVar rels W := ⟨markerName rels W, markerName_injective rels W⟩
  change packetVars (packetMap (e.trans (globalEmbedding rels W)) (markerPacket r)) = _
  rw [packetMap_vars, markerPacket_support]
  change _ = (LocalMarker.layout.support r |>.map e).map (globalEmbedding rels W)
  rw [Finset.map_map]

abbrev BoundedInput := TableInput × (ℕ × List ℕ)
def encSpecial : (ℕ × List ℕ) ↪ List Bool := encPair encNat (encList encNat)
def encBoundedInput : BoundedInput ↪ List Bool := encPair (encList encTemplateInput) encSpecial

def compileBounded (L : ℕ) (x : BoundedInput) : WeightedRows :=
  runTable 2 (fixedLibrary L) x.1 ++
    runIndexed 4 (fixedLibrary L) ((x.2.1,x.2.2,(1,1)),x.1.length) ++ markerWeighted

theorem compileBounded_polytime (L : ℕ) :
    ComputableInPolyTime (compileBounded L) encBoundedInput encWeightedRows := by
  have h : ComputableInPolyTime (id : BoundedInput → BoundedInput) encBoundedInput encBoundedInput := id'
  have hOrd := (runTable_polytime 2 (fixedLibrary L)).comp h.fst'
  have hSpecial := (runIndexed_polytime 4 (fixedLibrary L)).comp
    ((h.snd'.fst'.prod (h.snd'.snd'.prod (const (1,1)))).prod
      ((length_list encTemplateInput).comp h.fst'))
  have hac := listAppend (encPair encRow encMass)
  exact hac.comp ((hac.comp (hOrd.prod hSpecial)).prod (const markerWeighted))

end HaltingLCS.NativeLocalTemplates
