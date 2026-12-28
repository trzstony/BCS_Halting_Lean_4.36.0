import NativeRevisionGroupSearch
import Mathlib.Computability.Primrec.List

/-! Explicit finite enumeration for bounded-degree marked permutation witnesses.
This is a primitive-recursive decision procedure, not an unbounded search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionGroupSplit.Search
open Primrec

def lists {A : Type} (l : List A) : ℕ → List (List A)
  | 0 => [[]]
  | n+1 => l.flatMap fun a => (lists l n).map (List.cons a)

theorem lists_mem {A : Type} (l : List A) (n : ℕ) (w : List A) :
    w ∈ lists l n ↔ w.length = n ∧ ∀ a ∈ w, a ∈ l := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro h
      have hw : w = [] := by simpa [lists] using h
      subst w
      simp
    · rintro ⟨h,_⟩
      have hw : w = [] := List.length_eq_zero_iff.mp h
      subst w
      simp [lists]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨hlen,hsub⟩ := (ih v).mp hv
      refine ⟨by simp [hlen],?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hsub b hb
    · rintro ⟨hlen,hsub⟩
      cases w with
      | nil => simp at hlen
      | cons a w =>
        apply List.mem_flatMap.mpr
        refine ⟨a,hsub a (by simp),List.mem_map.mpr ⟨w,?_,rfl⟩⟩
        exact (ih w).mpr ⟨by simpa using hlen,fun b hb => hsub b (List.mem_cons_of_mem _ hb)⟩

theorem lists_rec {A : Type} [Primcodable A] : Primrec₂ (lists (A := A)) := by
  have h : Primrec₂ fun (l : List A) (x : ℕ × List (List A)) =>
      l.flatMap (fun a => x.2.map (List.cons a)) := by
    let X := List A × (ℕ × List (List A))
    have g : Primrec₂ fun (q : X) (a : A) => q.2.2.map (List.cons a) :=
      (list_map (snd.comp (snd.comp fst))
        ((list_cons.comp (snd.comp fst) snd).to₂)).to₂
    exact (list_flatMap fst g).to₂
  apply (Primrec.nat_rec (const [[]]) h).of_eq
  intro l n
  induction n with
  | zero => rfl
  | succ n ih => simp [lists,ih]

def pairLists (n : ℕ) : List (List ℕ × List ℕ) :=
  let l := lists (List.range n) n
  l.flatMap (fun a => l.map fun b => (a,b))

theorem pairLists_rec : Primrec pairLists := by
  let h := lists_rec.comp list_range Primrec.id
  exact list_flatMap h ((list_map (h.comp fst) ((snd.comp fst).pair snd).to₂).to₂)

def tables (k n : ℕ) : List Table := lists (pairLists n) k

theorem tables_rec : Primrec₂ tables :=
  (lists_rec.comp (pairLists_rec.comp snd) fst).to₂

theorem table_mem {k n : ℕ} {t : Table} (hk : t.length = k)
    (ht : ∀ p ∈ t, p.1.length = n ∧ p.2.length = n ∧
      (∀ j ∈ p.1, j < n) ∧ ∀ j ∈ p.2, j < n) :
    t ∈ tables k n := by
  apply (lists_mem _ _ _).mpr
  refine ⟨hk,?_⟩
  intro p hp
  obtain ⟨h1,h2,h3,h4⟩ := ht p hp
  have ha : p.1 ∈ lists (List.range n) n := (lists_mem _ _ _).mpr
    ⟨h1,fun j hj => List.mem_range.mpr (h3 j hj)⟩
  have hb : p.2 ∈ lists (List.range n) n := (lists_mem _ _ _).mpr
    ⟨h2,fun j hj => List.mem_range.mpr (h4 j hj)⟩
  exact List.mem_flatMap.mpr ⟨p.1,ha,List.mem_map.mpr ⟨p.2,hb,Prod.eta _⟩⟩

def boundedCheck (p : Wire) (D : ℕ) : Bool :=
  (List.range (D+1)).any fun n => (tables p.1 n).any fun t => check p (n,t)

theorem boundedCheck_rec : Primrec₂ boundedCheck := by
  let X := Wire × ℕ
  have h₁ : Primrec fun z : X => List.range (z.2+1) :=
    list_range.comp (Primrec.succ.comp snd)
  have h₂ : Primrec fun z : X × ℕ => tables z.1.1.1 z.2 :=
    tables_rec.comp (fst.comp (fst.comp fst)) snd
  have h₃ : Primrec₂ fun (z : X × ℕ) (t : Table) => check z.1.1 (z.2,t) :=
    (check_rec.comp (fst.comp (fst.comp fst)) ((snd.comp fst).pair snd)).to₂
  exact (list_any h₁ (list_any h₂ h₃).to₂).to₂

def BoundedPerm (p : Wire) (D : ℕ) : Prop := boundedCheck p D = true

def boundedFailure (p : Wire × ℕ) : Prop := boundedCheck p.1 p.2 = false

theorem boundedFailure_re : REPred boundedFailure :=
  (Primrec.eq.comp boundedCheck_rec (const false)).computablePred.to_re

theorem boundedFailure_iff (p : Wire) (D : ℕ) :
    boundedFailure (p,D) ↔ ¬ BoundedPerm p D := by
  cases h : boundedCheck p D <;> simp [boundedFailure,BoundedPerm,h]

theorem boundedPerm_mono (p : Wire) (d D : ℕ) (h : d ≤ D) :
    BoundedPerm p d → BoundedPerm p D := by
  simp only [BoundedPerm,boundedCheck,List.any_eq_true,List.mem_range]
  rintro ⟨n,hn,t,ht,hc⟩
  exact ⟨n,by omega,t,ht,hc⟩

theorem boundedPerm_accepts {p : Wire} {D : ℕ} (h : BoundedPerm p D) : AcceptsRaw p := by
  simp only [BoundedPerm,boundedCheck,List.any_eq_true,List.mem_range] at h
  obtain ⟨n,_,t,_,hc⟩ := h
  exact ⟨(n,t),hc⟩

theorem boundedPerm_typed_iff {k : ℕ} (R : List (Word (Fin k))) (m : Word (Fin k)) (D : ℕ) :
    BoundedPerm (k,R.map encodeWord,encodeWord m) D ↔
      ∃ n ≤ D, ∃ f : Fin k → Equiv.Perm (Fin n),
        (∀ r ∈ R, ev f r = 1) ∧ ev f m ≠ 1 := by
  constructor
  · intro h
    simp only [BoundedPerm,boundedCheck,List.any_eq_true,List.mem_range] at h
    obtain ⟨n,hn,t,_,ht⟩ := h
    exact ⟨n,by omega,bounded_permutation_decode R m t ht⟩
  · rintro ⟨n,hn,f,hR,hm⟩
    obtain ⟨t,hc,hk,ht⟩ := bounded_permutation_encode R m f hR hm
    simp only [BoundedPerm,boundedCheck,List.any_eq_true,List.mem_range]
    exact ⟨n,by omega,t,table_mem hk ht,hc⟩

#print axioms boundedCheck_rec
#print axioms boundedFailure_re
#print axioms boundedPerm_typed_iff
end HaltingLCS.NativeRevisionGroupSplit.Search

namespace HaltingLCS.NativeRevisionGroupSplit.Search
open Papers.LowTotalDegree.BCSHalting HaltingMarkerRepresentation
theorem typed_bounded_group_to_perm {k : ℕ} (R : List (Word (Fin k))) (m : Word (Fin k))
    (D : ℕ) {Q : Type} [Fintype Q] [Group Q] (hQ : Fintype.card Q ≤ D)
    (u : Fin k → Q) (hR : ∀ r ∈ R, ev u r = 1) (hm : ev u m ≠ 1) :
    BoundedPerm (k,R.map encodeWord,encodeWord m) D := by
  classical
  let e := Fintype.equivFin Q
  let ρ := e.permCongrHom.toMonoidHom.comp (leftRegular (Q := Q))
  apply (boundedPerm_typed_iff R m D).mpr
  refine ⟨Fintype.card Q,hQ,ρ ∘ u,?_,?_⟩
  · intro r hr
    rw [← ev_hom, hR r hr,map_one]
  · rw [← ev_hom]
    intro h
    apply hm
    change e.permCongrHom (leftRegular (ev u m)) = 1 at h
    have h' : leftRegular (ev u m) = 1 := by
      apply e.permCongrHom.injective
      simpa only [map_one] using h
    have hx := congrArg (fun f : Equiv.Perm Q => f 1) h'
    change ev u m * 1 = 1 at hx
    simpa using hx

/-- The order bound of a finite group transfers directly to its regular
permutation action, without any factorial blowup. -/
theorem bounded_group_to_perm {p : Wire} {k D : ℕ} (hv : WireValid k p)
    {Q : Type} [Fintype Q] [Group Q] (hQ : Fintype.card Q ≤ D)
    (u : ℕ → Q) (hR : ∀ r ∈ p.2.1, ev u r = 1) (hm : ev u p.2.2 ≠ 1) :
    BoundedPerm p D := by
  obtain ⟨R,m,h⟩ := rawValid_typed hv
  have he : p = (p.1,R.map encodeWord,encodeWord m) := Prod.ext rfl h.1
  rw [he]
  apply typed_bounded_group_to_perm R m D hQ (u ∘ Fin.val)
  · intro r hr
    rw [← eval_nat]
    apply hR
    rw [congrArg Prod.fst h.1]
    exact List.mem_map_of_mem hr
  · have hmEq : p.2.2 = wordNat m := congrArg Prod.snd h.1
    rw [← eval_nat,← hmEq]
    exact hm

/-- Transfer arbitrary finite permutation actions from a finite coordinate
type to Fin n without changing degree. -/
theorem bounded_arbitrary_perm {p : Wire} {k D : ℕ} (hv : WireValid k p)
    {N : Type} [Fintype N] (hN : Fintype.card N ≤ D)
    (u : ℕ → Equiv.Perm N) (hR : ∀ r ∈ p.2.1, ev u r = 1) (hm : ev u p.2.2 ≠ 1) :
    BoundedPerm p D := by
  obtain ⟨R,m,h⟩ := rawValid_typed hv
  have he : p = (p.1,R.map encodeWord,encodeWord m) := Prod.ext rfl h.1
  rw [he]
  let e := Fintype.equivFin N
  let ρ := e.permCongrHom.toMonoidHom
  apply (boundedPerm_typed_iff R m D).mpr
  refine ⟨Fintype.card N,hN,ρ ∘ u ∘ Fin.val,?_,?_⟩
  · intro r hr
    rw [← ev_hom,← eval_nat]
    rw [hR _ (by rw [congrArg Prod.fst h.1]; exact List.mem_map_of_mem hr),map_one]
  ·
    have hmEq : p.2.2 = wordNat m := congrArg Prod.snd h.1
    rw [← ev_hom,← eval_nat,← hmEq]
    intro hh
    change e.permCongrHom (ev u p.2.2) = 1 at hh
    apply hm
    apply e.permCongrHom.injective
    simpa only [map_one] using hh
#print axioms bounded_group_to_perm
#print axioms bounded_arbitrary_perm
end HaltingLCS.NativeRevisionGroupSplit.Search
