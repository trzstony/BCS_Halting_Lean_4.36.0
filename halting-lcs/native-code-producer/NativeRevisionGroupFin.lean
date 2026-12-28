import NativeRevisionGroupWireValidity
import NativeRevisionGroupQuotient

namespace HaltingLCS.NativeRevisionGroupSplit

def wordFin {n : ℕ} (w : Word ℕ) (h : validNames n w) : Word (Fin n) :=
  w.attach.map (fun a => (⟨a.val.1,h _ a.property⟩,a.val.2))

def wordNat {n : ℕ} (w : Word (Fin n)) : Word ℕ :=
  w.map (fun a => (a.1.val,a.2))

theorem wordNat_fin {n : ℕ} (w : Word ℕ) (h : validNames n w) :
    wordNat (wordFin w h) = w := by simp [wordFin,wordNat,List.map_map,Function.comp_def,List.attach_map_subtype_val]

theorem wordNat_valid {n : ℕ} (w : Word (Fin n)) : validNames n (wordNat w) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact b.1.isLt

theorem wordNat_injective (n : ℕ) : Function.Injective (@wordNat n) := by
  apply List.map_injective_iff.mpr
  intro a b h
  exact Prod.ext (Fin.ext (congrArg (fun x : ℕ × Bool => x.1) h))
    (congrArg (fun x : ℕ × Bool => x.2) h)

theorem wordFin_nat {n : ℕ} (w : Word (Fin n)) :
    wordFin (wordNat w) (wordNat_valid w) = w := by
  apply wordNat_injective n
  exact wordNat_fin _ _

theorem eval_nat {G : Type} [Group G] {n : ℕ} (u : ℕ → G) (w : Word (Fin n)) :
    ev u (wordNat w) = ev (u ∘ Fin.val) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change letter u (a.1.val,a.2) * ev u (wordNat w) = _
    rw [ih]
    rfl

def extendFin {G : Type} [Group G] {n : ℕ} (u : Fin n → G) (a : ℕ) : G :=
  if h : a<n then u ⟨a,h⟩ else 1

theorem eval_extend {G : Type} [Group G] {n : ℕ} (u : Fin n → G) (w : Word (Fin n)) :
    ev (extendFin u) (wordNat w) = ev u w := by
  rw [eval_nat]
  congr 1
  funext i
  simp [extendFin, i.isLt]

theorem assignments_fin_iff {G : Type} [Group G] {n : ℕ}
    (R : List (Word (Fin n))) (m : Word (Fin n)) :
    (∃ u : Fin n → G, (∀ w ∈ R, ev u w = 1) ∧ ev u m ≠ 1) ↔
    ∃ u : ℕ → G, (∀ w ∈ R.map wordNat, ev u w = 1) ∧ ev u (wordNat m) ≠ 1 := by
  constructor
  · rintro ⟨u,hu,hm⟩
    refine ⟨extendFin u, ?_, ?_⟩
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      rw [eval_extend]
      exact hu v hv
    · rwa [eval_extend]
  · rintro ⟨u,hu,hm⟩
    refine ⟨u ∘ Fin.val, ?_, ?_⟩
    · intro w hw
      rw [← eval_nat]
      exact hu _ (List.mem_map_of_mem hw)
    · rwa [← eval_nat]

theorem fin_quotient_iff {n : ℕ} (R : List (Word (Fin n))) (m : Word (Fin n)) :
    finiteQuotient R m ↔ finiteQuotient (R.map wordNat) (wordNat m) := by
  constructor
  · rintro ⟨G,hG,hF,f,_,hm⟩
    let : Group G := hG
    let : Finite G := hF
    obtain ⟨h,n⟩ := quotient_assignment _ _ f hm
    obtain ⟨u,hu,hn⟩ := (assignments_fin_iff R m).mp ⟨_,h,n⟩
    exact assignment_quotient _ _ u hu hn
  · rintro ⟨G,hG,hF,f,_,hm⟩
    let : Group G := hG
    let : Finite G := hF
    obtain ⟨h,n⟩ := quotient_assignment _ _ f hm
    obtain ⟨u,hu,hn⟩ := (assignments_fin_iff R m).mpr ⟨_,h,n⟩
    exact assignment_quotient _ _ u hu hn

theorem exists_fin_rows {n : ℕ} (R : List (Word ℕ)) (h : ∀ w ∈ R, validNames n w) :
    ∃ S : List (Word (Fin n)), S.map wordNat = R := by
  refine ⟨R.attach.map (fun a => wordFin a.val (h _ a.property)),?_⟩
  simp only [List.map_map,Function.comp_def,wordNat_fin]
  simp

#print axioms fin_quotient_iff
#print axioms exists_fin_rows
end HaltingLCS.NativeRevisionGroupSplit
