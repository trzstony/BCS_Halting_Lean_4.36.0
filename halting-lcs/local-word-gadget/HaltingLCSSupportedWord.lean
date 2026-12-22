import HaltingLCSLocalWord

/-! Restrict each word gadget to the actual set of distinct letters in
that word, then realise the original names as shared across gadgets. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace HaltingLCS.LocalWord

open Finset
open Papers.LowTotalDegree.BCSHalting
open BaseSlofstraCompiler BaseSlofstraReverse HaltingConjugacyWords

variable {I G : Type} [DecidableEq I] [Group G]

abbrev Names (w : List I) := ↥w.toFinset

def relabel (w : List I) (i : Fin w.length) : Names w :=
  ⟨w[i.val], List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩

def supportedWord (w : List I) : List (Names w) := List.ofFn (relabel w)

@[simp] theorem supportedWord_length (w : List I) : (supportedWord w).length = w.length := by
  simp [supportedWord]

@[simp] theorem supportedWord_labels (w : List I) :
    (supportedWord w).map Subtype.val = w := by
  rw [supportedWord, List.map_ofFn]
  exact List.ofFn_getElem

theorem supportedWord_all (w : List I) (j : Names w) : j ∈ supportedWord w := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp j.property)
  exact List.mem_ofFn.mpr ⟨i, Subtype.ext hi⟩

theorem eval_map_labels {J : Type} (f : I → G) (g : J → I) (w : List J) :
    eval (f ∘ g) w = eval f (w.map g) := by
  simp [eval, List.map_map]

theorem supported_compiled_word {w : List I} (A : Model (layout (supportedWord w)) G)
    (f : I → G)
    (hf : ∀ i : Names w, f i.val = A.val (publicName (supportedWord w) i)) :
    eval f w = 1 := by
  rw [← supportedWord_labels w, ← eval_map_labels]
  exact (eval_congr hf _).trans (compiled_word A)

theorem signed_eq_on_support (f : I → G) (w : HaltingGroupWitness.Word I)
    (hSq : ∀ t ∈ w, f t.1 * f t.1 = 1) :
    HaltingGroupWitness.value f w = eval f (w.map Prod.fst) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨i, b⟩ := t
    have hi : f i * f i = 1 := hSq (i, b) List.mem_cons_self
    have hw := ih (fun j hj => hSq j (List.mem_cons_of_mem _ hj))
    cases b <;> simp [hw, inv_eq_of_mul_eq_one_right hi]

theorem supported_compiled_signed_word {w : HaltingGroupWitness.Word I}
    (A : Model (layout (supportedWord (w.map Prod.fst))) G) (f : I → G)
    (hf : ∀ i : Names (w.map Prod.fst), f i.val =
      A.val (publicName (supportedWord (w.map Prod.fst)) i)) :
    HaltingGroupWitness.value f w = 1 := by
  have hSq : ∀ t ∈ w, f t.1 * f t.1 = 1 := by
    intro t ht
    let i : Names (w.map Prod.fst) := ⟨t.1, List.mem_toFinset.mpr (List.mem_map_of_mem ht)⟩
    have h := A.inv (publicName (supportedWord (w.map Prod.fst)) i)
    rw [← hf i] at h
    exact h
  rw [signed_eq_on_support f w hSq]
  exact supported_compiled_word A f hf

abbrev FamilyCompiledName {K : Type} (w : K → List I) :=
  I ⊕ (Σ k : K, Aux (supportedWord (w k)))

/-- Public names use the original variable names. All auxiliary names
carry a disjoint word occurrence tag. -/
def scopedName {K : Type} (w : K → List I) (k : K)
    (v : LVar (Names (w k)) (supportedWord (w k)).length) : FamilyCompiledName w :=
  if h : readPublic (supportedWord (w k)) v = none then .inr ⟨k, v, h⟩
  else .inl ((readPublic (supportedWord (w k)) v).get (Option.isSome_iff_ne_none.mpr h)).val

theorem scopedName_public {K : Type} (w : K → List I) (k : K) (i : Names (w k)) :
    scopedName w k (publicName (supportedWord (w k)) i) = .inl i.val := by
  simp [scopedName, readPublic_name]

theorem scopedName_private {K : Type} (w : K → List I) (k : K) (v : Aux (supportedWord (w k))) :
    scopedName w k v.val = .inr ⟨k, v⟩ := by
  simp [scopedName, v.property]

theorem scopedName_injective {K : Type} (w : K → List I) (k : K) :
    Function.Injective (scopedName w k) := by
  intro u v h
  cases hu : readPublic (supportedWord (w k)) u with
  | none =>
    rw [scopedName_private w k ⟨u, hu⟩] at h
    cases hv : readPublic (supportedWord (w k)) v with
    | none =>
      rw [scopedName_private w k ⟨v, hv⟩] at h
      exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
    | some j =>
      rw [(readPublic_eq_some _ _ _).mp hv, scopedName_public] at h
      cases h
  | some i =>
    rw [(readPublic_eq_some _ _ _).mp hu, scopedName_public] at h
    cases hv : readPublic (supportedWord (w k)) v with
    | none =>
      rw [scopedName_private w k ⟨v, hv⟩] at h
      cases h
    | some j =>
      rw [(readPublic_eq_some _ _ _).mp hv, scopedName_public] at h
      exact ((readPublic_eq_some _ _ _).mp hu).trans
        ((congrArg (publicName _) (Subtype.ext (Sum.inl.inj h))).trans
          ((readPublic_eq_some _ _ _).mp hv).symm)

/-- Distinct local systems can overlap only at the shared original names.
This includes distinct occurrences of an identical input word. -/
theorem distinct_scope_agreement {K : Type} {w : K → List I} {k l : K} (hkl : k ≠ l)
    {u : LVar (Names (w k)) (supportedWord (w k)).length}
    {v : LVar (Names (w l)) (supportedWord (w l)).length} :
    scopedName w k u = scopedName w l v ↔
      ∃ (i : Names (w k)) (j : Names (w l)), i.val = j.val ∧
        u = publicName (supportedWord (w k)) i ∧
        v = publicName (supportedWord (w l)) j := by
  constructor
  · intro h
    cases hu : readPublic (supportedWord (w k)) u with
    | none =>
      rw [scopedName_private w k ⟨u, hu⟩] at h
      cases hv : readPublic (supportedWord (w l)) v with
      | none =>
        rw [scopedName_private w l ⟨v, hv⟩] at h
        exact (hkl (congrArg Sigma.fst (Sum.inr.inj h))).elim
      | some j =>
        rw [(readPublic_eq_some _ _ _).mp hv, scopedName_public] at h
        cases h
    | some i =>
      rw [(readPublic_eq_some _ _ _).mp hu, scopedName_public] at h
      cases hv : readPublic (supportedWord (w l)) v with
      | none =>
        rw [scopedName_private w l ⟨v, hv⟩] at h
        cases h
      | some j =>
        rw [(readPublic_eq_some _ _ _).mp hv, scopedName_public] at h
        exact ⟨i, j, Sum.inl.inj h, (readPublic_eq_some _ _ _).mp hu,
          (readPublic_eq_some _ _ _).mp hv⟩
  · rintro ⟨i, j, h, rfl, rfl⟩
    simp [scopedName_public, h]

end HaltingLCS.LocalWord
