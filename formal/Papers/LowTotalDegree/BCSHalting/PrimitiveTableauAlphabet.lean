module

public import Papers.LowTotalDegree.BCSHalting.TableauPeriodicRules
public import Papers.LowTotalDegree.BCSHalting.PrimitiveWangPatches
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! The length-dependent site alphabet as a sorted primitive natural
enumeration, with exactly the original Encodable label order. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrimitiveTableauAlphabet

open Primrec TableauPeriodicRules TableauTM0
open Cslib.WangTile.Robinson (Index)

abbrev Prefix (Γ Λ : Type) := Bool × Bool × Bool × Bool × Index × Cell Γ Λ
abbrev Raw (Γ Λ : Type) := Prefix Γ Λ × Option ℕ

def rawOf {Γ Λ : Type} {k : ℕ} (s : Site Γ Λ k) : Raw Γ Λ :=
  ((s.v, s.h, s.east, s.north, s.index, s.cell), s.phase.map Fin.val)

theorem rawOf_injective {Γ Λ : Type} {k : ℕ} : Function.Injective (@rawOf Γ Λ k) := by
  rintro ⟨a, b, c, d, e, f, p⟩ ⟨a', b', c', d', e', f', q⟩ h
  simp only [rawOf, Site.v, Site.h, Site.east, Site.north, Site.index, Site.cell, Site.phase,
    Prod.mk.injEq] at h ⊢
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1,
    h.1.2.2.2.2.2, Option.map_injective Fin.val_injective h.2⟩

variable {Γ Λ : Type} [Primcodable Γ] [Primcodable Λ]

def rawKey (p : Raw Γ Λ) : ℕ :=
  Encodable.encode ((p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1,
    p.1.2.2.2.2.1, p.1.2.2.2.2.2, p.2) :
    Bool × Bool × Bool × Bool × Index × Cell Γ Λ × Option ℕ)

theorem rawKey_injective : Function.Injective (@rawKey Γ Λ _ _) := by
  rintro ⟨⟨a, b, c, d, e, f⟩, p⟩ ⟨⟨a', b', c', d', e', f'⟩, q⟩ h
  have he := Encodable.encode_injective h
  have h' : a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ p = q := by
    simpa only [Prod.mk.injEq] using he
  rcases h' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

theorem rawKey_encode {k : ℕ} (p : Site Γ Λ k) : rawKey (rawOf p) = Encodable.encode p := by
  rcases p with ⟨a, b, c, d, e, f, g⟩
  cases g <;> rfl

variable [Fintype Γ] [Fintype Λ]

instance rawDecidableEq : DecidableEq (Raw Γ Λ) :=
  Encodable.decidableEqOfEncodable (Raw Γ Λ)

def phases (k : ℕ) : List (Option ℕ) := none :: (List.range (k + 1)).map some

def unsorted (k : ℕ) : List (Raw Γ Λ) :=
  WangPatchCompiler.product (Encodable.sortedUniv (Prefix Γ Λ)) (phases k)

private theorem unsorted_has {k : ℕ} (p : Site Γ Λ k) : rawOf p ∈ unsorted k := by
  rcases p with ⟨a, b, c, d, e, f, g⟩
  have hp : (g.map Fin.val) ∈ phases k := by
    cases g with
    | none => simp [phases]
    | some i => simpa [phases] using Nat.le_of_lt_succ i.isLt
  exact List.mem_flatMap.mpr ⟨(a, b, c, d, e, f), Encodable.mem_sortedUniv _,
    List.mem_map.mpr ⟨g.map Fin.val, hp, rfl⟩⟩

private theorem unsorted_of_mem {k : ℕ} {s : Raw Γ Λ} (h : s ∈ unsorted k) :
    ∃ p : Site Γ Λ k, rawOf p = s := by
  obtain ⟨⟨a, b, c, d, e, f⟩, _, ho⟩ := List.mem_flatMap.mp h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ho
  rcases g with _ | g
  · exact ⟨(a, b, c, d, e, f, none), rfl⟩
  · have hg' : g < k + 1 := by simpa [phases] using hg
    exact ⟨(a, b, c, d, e, f, some ⟨g, hg'⟩), rfl⟩

def ordered (k : ℕ) : List (Raw Γ Λ) :=
  ((unsorted k).dedup).insertionSort fun a b => rawKey a ≤ rawKey b

theorem ordered_eq (k : ℕ) :
    ordered (Γ := Γ) (Λ := Λ) k =
      (Encodable.sortedUniv (Site Γ Λ k)).map rawOf := by
  let r : Raw Γ Λ → Raw Γ Λ → Prop := fun a b => rawKey a ≤ rawKey b
  have h₁ : (ordered (Γ := Γ) (Λ := Λ) k).Nodup :=
    (List.perm_insertionSort r _).nodup_iff.mpr (List.nodup_dedup _)
  have h₂ : ((Encodable.sortedUniv (Site Γ Λ k)).map rawOf).Nodup :=
    (Encodable.sortedUniv_nodup _).map rawOf_injective
  have hm (a : Raw Γ Λ) : a ∈ ordered (Γ := Γ) (Λ := Λ) k ↔
      a ∈ (Encodable.sortedUniv (Site Γ Λ k)).map rawOf := by
    rw [ordered, List.mem_insertionSort, List.mem_dedup]
    constructor
    · intro ha
      obtain ⟨p, rfl⟩ := unsorted_of_mem ha
      exact List.mem_map.mpr ⟨p, Encodable.mem_sortedUniv _, rfl⟩
    · rintro ha
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
      exact unsorted_has p
  have hp : List.Perm (ordered (Γ := Γ) (Λ := Λ) k)
      ((Encodable.sortedUniv (Site Γ Λ k)).map rawOf) :=
    (List.perm_ext_iff_of_nodup h₁ h₂).mpr hm
  have : Std.Total r := ⟨fun a b => le_total (rawKey a) (rawKey b)⟩
  have : IsTrans (Raw Γ Λ) r := ⟨fun _ _ _ => le_trans⟩
  have hs₁ : (ordered (Γ := Γ) (Λ := Λ) k).Pairwise r := by
    unfold ordered
    exact List.pairwise_insertionSort r _
  have hs₂ : ((Encodable.sortedUniv (Site Γ Λ k)).map rawOf).Pairwise r := by
    have : Std.Antisymm (fun a b : Site Γ Λ k => Encodable.encode a ≤ Encodable.encode b) :=
      ⟨fun _ _ hab hba => Encodable.encode_injective (le_antisymm hab hba)⟩
    unfold Encodable.sortedUniv
    apply List.Pairwise.map
    · intro a b h
      change rawKey (rawOf a) ≤ rawKey (rawOf b)
      simpa only [rawKey_encode] using h
    · exact Finset.pairwise_sort _ _
  have : Std.Antisymm r := ⟨fun _ _ hab hba => rawKey_injective (le_antisymm hab hba)⟩
  exact hp.eq_of_pairwise' hs₁ hs₂

private theorem orderedInsert_rec {A : Type} [Primcodable A]
    (r : A → A → Prop) [DecidableRel r] (hr : PrimrecRel r) :
    Primrec₂ (List.orderedInsert r) := by
  have ha : Primrec fun z : (A × List A) × (A × List A × List A) => z.1.1 := fst.comp fst
  have hb : Primrec fun z : (A × List A) × (A × List A × List A) => z.2.1 := fst.comp snd
  have ht : Primrec fun z : (A × List A) × (A × List A × List A) => z.2.2.1 :=
    fst.comp (snd.comp snd)
  have ht' : Primrec fun z : (A × List A) × (A × List A × List A) => z.2.2.2 :=
    snd.comp (snd.comp snd)
  apply (list_rec snd (list_cons.comp fst (const [])) <| to₂ <|
    Primrec.ite (hr.comp ha hb) (list_cons.comp ha (list_cons.comp hb ht))
      (list_cons.comp hb ht')).of_eq
  rintro ⟨a, l⟩
  induction l with
  | nil => rw [List.orderedInsert_nil]
  | cons b l ih =>
    simp [List.orderedInsert_cons, ih]

private theorem insertionSort_rec {A : Type} [Primcodable A]
    (r : A → A → Prop) [DecidableRel r] (hr : PrimrecRel r) :
    Primrec (List.insertionSort r) := by
  have h : Primrec fun l : List A => l.foldr (List.orderedInsert r) [] :=
    list_foldr .id (const []) (((orderedInsert_rec r hr).comp (fst.comp snd) (snd.comp snd)).to₂)
  refine h.of_eq fun l => ?_
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, List.insertionSort_cons, ih]

omit [Fintype Γ] [Fintype Λ] in
private theorem rawKey_rec : Primrec (@rawKey Γ Λ _ _) := by
  have h₁ : Primrec fun p : Raw Γ Λ => p.1.1 := fst.comp fst
  have h₂ : Primrec fun p : Raw Γ Λ => p.1.2.1 := fst.comp (snd.comp fst)
  have h₃ : Primrec fun p : Raw Γ Λ => p.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have h₄ : Primrec fun p : Raw Γ Λ => p.1.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have h₅ : Primrec fun p : Raw Γ Λ => p.1.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  have h₆ : Primrec fun p : Raw Γ Λ => p.1.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  exact Primrec.encode.comp (h₁.pair (h₂.pair (h₃.pair (h₄.pair (h₅.pair (h₆.pair snd))))))

theorem phases_rec : Primrec phases :=
  list_cons.comp (const none) (list_map (list_range.comp succ) (option_some.comp snd).to₂)

theorem ordered_rec : Primrec (ordered (Γ := Γ) (Λ := Λ)) := by
  have hU : Primrec (unsorted (Γ := Γ) (Λ := Λ)) :=
    PrimitiveWangPatches.product_rec.comp (const _) phases_rec
  let r := fun a b : Raw Γ Λ => rawKey a ≤ rawKey b
  unfold ordered
  exact (insertionSort_rec r (nat_le.comp (rawKey_rec.comp fst) (rawKey_rec.comp snd))).comp
    (PrecisionGateComputability.dedup_rec.comp hU)

end Papers.LowTotalDegree.BCSHalting.PrimitiveTableauAlphabet
