import HaltingLCSSupportedWord

/-! An occurrence-preserving renaming of the actual supported word gadget.
No collision decision or row reordering is introduced. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

namespace HaltingLCS.LocalWord.Rename

open Finset Papers.LowTotalDegree.BCSHalting
open BaseSlofstraCompiler

variable {I J V V' C C' X X' : Type}

def varMap (e : I → J) {n : ℕ} : Var I n → Var J n
  | .x i => .x (e i)
  | .y i => .y (e i)
  | .b i j => .b (e i) (e j)
  | .s => .s
  | .d b => .d b
  | .z i => .z (e i)
  | .mid b p => .mid b p

def varEquivSame (e : I ≃ J) (n : ℕ) : Var I n ≃ Var J n where
  toFun := varMap e
  invFun := varMap e.symm
  left_inv x := by cases x <;> simp [varMap]
  right_inv x := by cases x <;> simp [varMap]

def varEquiv (e : I ≃ J) {n m : ℕ} (h : n = m) : Var I n ≃ Var J m := by
  subst m
  exact varEquivSame e n

@[simp] theorem varEquiv_x (e : I ≃ J) {n m : ℕ} (h : n = m) (i : I) :
    varEquiv e h (.x i) = .x (e i) := by subst m; rfl
@[simp] theorem varEquiv_y (e : I ≃ J) {n m : ℕ} (h : n = m) (i : I) :
    varEquiv e h (.y i) = .y (e i) := by subst m; rfl
@[simp] theorem varEquiv_b (e : I ≃ J) {n m : ℕ} (h : n = m) (i j : I) :
    varEquiv e h (.b i j) = .b (e i) (e j) := by subst m; rfl
@[simp] theorem varEquiv_s (e : I ≃ J) {n m : ℕ} (h : n = m) :
    varEquiv e h .s = .s := by subst m; rfl
@[simp] theorem varEquiv_d (e : I ≃ J) {n m : ℕ} (h : n = m) (b : Bool) :
    varEquiv e h (.d b) = .d b := by subst m; rfl
@[simp] theorem varEquiv_z (e : I ≃ J) {n m : ℕ} (h : n = m) (i : I) :
    varEquiv e h (.z i) = .z (e i) := by subst m; rfl

@[simp] theorem varEquiv_position [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    {n m : ℕ} (h : n = m) (b : Bool) (p : Fin (n + 1)) :
    varEquiv e h (atPosition n b p) = atPosition m b (p.cast (congrArg (· + 1) h)) := by
  subst m
  have hp : p.cast (congrArg (· + 1) (rfl : n = n)) = p := Fin.ext rfl
  rw [hp]
  unfold atPosition
  by_cases h' : 0 < p.val ∧ p.val < n
  · rw [dite_eq_left h', dite_eq_left h']; rfl
  · rw [dite_eq_right h', dite_eq_right h']; rfl

def conjEquiv (e : I ≃ J) {n m : ℕ} (h : n = m) : ConjIdx I n ≃ ConjIdx J m :=
  e.sumCongr ((e.prodCongr (Equiv.refl Bool)).sumCongr
    ((Equiv.refl Bool).prodCongr (finCongr h)))

def niceMap (e : V → V') (d : C → C') : NiceVar V C → NiceVar V' C'
  | .old v => .old (e v)
  | .y v => .y (e v)
  | .z v => .z (e v)
  | .w v => .w (e v)
  | .f => .f
  | .cross c => .cross (d c)

def niceEquiv (e : V ≃ V') (d : C ≃ C') : NiceVar V C ≃ NiceVar V' C' where
  toFun := niceMap e d
  invFun := niceMap e.symm d.symm
  left_inv x := by cases x <;> simp [niceMap]
  right_inv x := by cases x <;> simp [niceMap]

def sixMap (e : V → V') (d : C → C') : SixVar V C → SixVar V' C'
  | .old v => .old (e v)
  | .aux c j => .aux (d c) j

def sixEquiv (e : V ≃ V') (d : C ≃ C') : SixVar V C ≃ SixVar V' C' where
  toFun := sixMap e d
  invFun := sixMap e.symm d.symm
  left_inv x := by cases x <;> simp [sixMap]
  right_inv x := by cases x <;> simp [sixMap]

def finalVarEquiv (e : V ≃ V') (d : C ≃ C') : FinalVar V C ≃ FinalVar V' C' :=
  sixEquiv (niceEquiv e d) (e.sumCongr d)

def finalRowEquiv (a : X ≃ X') (e : V ≃ V') (d : C ≃ C') :
    FinalRow X V C ≃ FinalRow X' V' C' :=
  (a.sumCongr (e.sumCongr (e.sumCongr d))).sumCongr
    ((e.sumCongr d).prodCongr (Equiv.refl (Fin 6)))

def wordVarEquiv (e : I ≃ J) {n m : ℕ} (h : n = m) : LVar I n ≃ LVar J m :=
  finalVarEquiv (varEquiv e h) (conjEquiv e h)

def wordRowEquiv (e : I ≃ J) {n m : ℕ} (h : n = m) : LRow I n ≃ LRow J m :=
  finalRowEquiv (e.prodCongr e) (varEquiv e h) (conjEquiv e h)

private theorem map_triple_support [DecidableEq V] [DecidableEq V'] (e : V ≃ V')
    (a : Triple V) (b : Triple V')
    (ha : e a.a = b.a) (hb : e a.b = b.b) (hc : e a.c = b.c) :
    a.support.map e.toEmbedding = b.support := by
  simp [Triple.support, ha, hb, hc]

section Compiler

open BaseGame
variable [DecidableEq V] [DecidableEq V'] [DecidableEq C] [DecidableEq C']
variable (D : Layout X V) (D' : Layout X' V') (c : C → Conjugacy V) (c' : C' → Conjugacy V')
variable (a : X ≃ X') (e : V ≃ V') (d : C ≃ C')
variable (hD : ∀ i, (D.support i).map e.toEmbedding = D'.support (a i))
variable (hc : ∀ i, e (c i).conjugator = (c' (d i)).conjugator ∧
  e (c i).source = (c' (d i)).source ∧ e (c i).target = (c' (d i)).target)
include hD hc

theorem compile_support (r : FinalRow X V C) :
    ((compile D c).support r).map (finalVarEquiv e d).toEmbedding =
      (compile D' c').support (finalRowEquiv a e d r) := by
  rcases r with ( (i | (v | (v | k))) | ⟨v | k, j⟩ )
  · change (((D.support i).map niceOld).map sixOld).map (finalVarEquiv e d).toEmbedding =
      ((D'.support (a i)).map niceOld).map sixOld
    simp only [Finset.map_map, ← hD i]
    congr 1
  · have he : sixOld.trans (finalVarEquiv e d).toEmbedding =
      (niceEquiv e d).toEmbedding.trans sixOld := rfl
    change (((niceExtra c (.inl v)).support).map sixOld).map (finalVarEquiv e d).toEmbedding =
      ((niceExtra c' (.inl (e v))).support).map sixOld
    rw [Finset.map_map, he, ← Finset.map_map]
    congr 1
  · have he : sixOld.trans (finalVarEquiv e d).toEmbedding =
      (niceEquiv e d).toEmbedding.trans sixOld := rfl
    change (((niceExtra c (.inr (.inl v))).support).map sixOld).map
      (finalVarEquiv e d).toEmbedding = ((niceExtra c' (.inr (.inl (e v)))).support).map sixOld
    rw [Finset.map_map, he, ← Finset.map_map]
    congr 1
  · have he : sixOld.trans (finalVarEquiv e d).toEmbedding =
      (niceEquiv e d).toEmbedding.trans sixOld := rfl
    change (((niceExtra c (.inr (.inr k))).support).map sixOld).map
      (finalVarEquiv e d).toEmbedding = ((niceExtra c' (.inr (.inr (d k)))).support).map sixOld
    rw [Finset.map_map, he, ← Finset.map_map]
    congr 1
    apply map_triple_support
    · exact congrArg NiceVar.y (hc k).2.1
    · exact congrArg NiceVar.z (hc k).2.2
    · rfl
  · fin_cases j <;> apply map_triple_support <;> rfl
  · obtain ⟨h₁,h₂,h₃⟩ := hc k
    fin_cases j <;> apply map_triple_support <;>
      first | rfl | exact congrArg (SixVar.old ∘ NiceVar.w) h₁ |
        exact congrArg (SixVar.old ∘ NiceVar.y) h₂ |
        exact congrArg (SixVar.old ∘ NiceVar.z) h₃

end Compiler

section Words

variable [DecidableEq I] [DecidableEq J]

theorem word_support (w : List I) (u : List J) (e : I ≃ J)
    (h : w.length = u.length) (hGet : ∀ i : Fin w.length, e (w.get i) = u.get (i.cast h))
    (r : LRow I w.length) :
    ((layout w).support r).map (wordVarEquiv e h).toEmbedding =
      (layout u).support (wordRowEquiv e h r) := by
  refine compile_support (coreRows w) (coreRows u) (conditions w) (conditions u)
    (e.prodCongr e) (varEquiv e h) (conjEquiv e h) ?_ ?_ r
  · intro i
    obtain ⟨i,j⟩ := i
    change ({Var.x i,Var.y j,Var.b i j} : Finset (Var I w.length)).map
      (varEquiv e h).toEmbedding = {Var.x (e i), Var.y (e j), Var.b (e i) (e j)}
    simp
  · rintro (i | (⟨i,b⟩ | ⟨b,i⟩))
    · simp [conditions, conjEquiv]
    · cases b <;> simp [conditions, conjEquiv]
    · have hp : (i.succ).cast (congrArg (· + 1) h) = (i.cast h).succ := Fin.ext rfl
      have hq : (i.castSucc).cast (congrArg (· + 1) h) = (i.cast h).castSucc := Fin.ext rfl
      change varEquiv e h (.x (w.get i)) = .x (u.get (i.cast h)) ∧
        varEquiv e h (atPosition w.length b i.succ) = atPosition u.length b (i.cast h).succ ∧
        varEquiv e h (atPosition w.length b i.castSucc) =
          atPosition u.length b (i.cast h).castSucc
      simp [hp, hq]
      exact hGet i

@[simp] theorem wordVarEquiv_public (w : List I) (u : List J) (e : I ≃ J)
    (h : w.length = u.length) (i : I) :
    wordVarEquiv e h (publicName w i) = publicName u (e i) :=
  congrArg (SixVar.old ∘ NiceVar.old) (varEquiv_x e h i)

theorem wordVarEquiv_readPublic (w : List I) (u : List J) (e : I ≃ J)
    (h : w.length = u.length) (v : LVar I w.length) :
    readPublic u (wordVarEquiv e h v) = (readPublic w v).map e := by
  rcases hv : readPublic w v with _ | i
  · cases hu : readPublic u (wordVarEquiv e h v) with
    | none => rfl
    | some j =>
      have hj := (readPublic_eq_some _ _ _).mp hu
      have he : wordVarEquiv e h v = wordVarEquiv e h (publicName w (e.symm j)) := by
        simpa only [wordVarEquiv_public, Equiv.apply_symm_apply] using hj
      rw [(wordVarEquiv e h).injective he, readPublic_name] at hv
      contradiction
  · simp [(readPublic_eq_some _ _ _).mp hv, readPublic_name]

def auxEquiv (w : List I) (u : List J) (e : I ≃ J)
    (h : w.length = u.length) : Aux w ≃ Aux u :=
  (wordVarEquiv e h).subtypeEquiv fun v => by
    rw [wordVarEquiv_readPublic]
    cases readPublic w v <;> simp

/-- An injective alphabet map is bijective on the letters that actually
occur in a given word. -/
noncomputable def namesEquiv (w : List I) (f : I ↪ J) :
    Names w ≃ Names (w.map f) where
  toFun i := ⟨f i.val, List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp i.property))⟩
  invFun j := ⟨Classical.choose (List.mem_map.mp (List.mem_toFinset.mp j.property)),
    List.mem_toFinset.mpr (Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp j.property))).1⟩
  left_inv i := by
    apply Subtype.ext
    apply f.injective
    exact (Classical.choose_spec (List.mem_map.mp
      (List.mem_toFinset.mp (List.mem_toFinset.mpr
        (List.mem_map_of_mem (List.mem_toFinset.mp i.property)))))).2
  right_inv j := by
    apply Subtype.ext
    exact (Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp j.property))).2

theorem namesEquiv_val (w : List I) (f : I ↪ J) (i : Names w) :
    (namesEquiv w f i).val = f i.val := rfl

theorem supported_get (w : List I) (i : Fin (supportedWord w).length) :
    ((supportedWord w).get i).val = w.get (i.cast (supportedWord_length w)) := by
  have h := congrArg (fun x : List I => x[i.val]?) (supportedWord_labels w)
  simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt] at h
  have hi : i.val < w.length := (supportedWord_length w) ▸ i.isLt
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

end Words

section Supported
variable [DecidableEq I] [DecidableEq J]
variable {w : List I} {u : List J} (f : I ↪ J) (hu : w.map f = u)

noncomputable def supportedNameEquiv : Names w ≃ Names u := by
  subst u
  exact namesEquiv w f

theorem supportedNameEquiv_val (i : Names w) :
    (supportedNameEquiv f hu i).val = f i.val := by
  subst u
  rfl

include hu in
theorem supportedLength : (supportedWord w).length = (supportedWord u).length := by
  subst u
  simp

theorem supported_get_equiv (i : Fin (supportedWord w).length) :
    supportedNameEquiv f hu ((supportedWord w).get i) =
      (supportedWord u).get (i.cast (supportedLength f hu)) := by
  apply Subtype.ext
  rw [supportedNameEquiv_val, supported_get, supported_get]
  subst u
  simp

noncomputable def supportedVarEquiv :
    LVar (Names w) (supportedWord w).length ≃ LVar (Names u) (supportedWord u).length :=
  wordVarEquiv (supportedNameEquiv f hu) (supportedLength f hu)

noncomputable def supportedRowEquiv :
    LRow (Names w) (supportedWord w).length ≃ LRow (Names u) (supportedWord u).length :=
  wordRowEquiv (supportedNameEquiv f hu) (supportedLength f hu)

noncomputable def supportedAuxEquiv : Aux (supportedWord w) ≃ Aux (supportedWord u) :=
  auxEquiv _ _ (supportedNameEquiv f hu) (supportedLength f hu)

theorem supported_support (r : LRow (Names w) (supportedWord w).length) :
    ((layout (supportedWord w)).support r).map (supportedVarEquiv f hu).toEmbedding =
      (layout (supportedWord u)).support (supportedRowEquiv f hu r) :=
  word_support _ _ _ _ (supported_get_equiv f hu) r

@[simp] theorem supportedVarEquiv_public (i : Names w) :
    supportedVarEquiv f hu (publicName (supportedWord w) i) =
      publicName (supportedWord u) (supportedNameEquiv f hu i) :=
  wordVarEquiv_public _ _ _ _ _

theorem supportedAuxEquiv_val (a : Aux (supportedWord w)) :
    (supportedAuxEquiv f hu a).val = supportedVarEquiv f hu a.val := rfl

end Supported
end HaltingLCS.LocalWord.Rename
