module

public import Mathlib.Logic.Equiv.List
public import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic

/-! The encodings used by the certificate search reject noncanonical
numeric aliases. This property is proved for sums, dependent products,
subtypes, and arbitrary word/certificate lists. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseCodeCanonical

open Encodable

class Canonical (α : Type) [Encodable α] : Prop where
  eq_encode {n : ℕ} {a : α} : decode n = some a → n = encode a

theorem decode_iff {α : Type} [Encodable α] [Canonical α] {n : ℕ} {a : α} :
    decode n = some a ↔ n = encode a :=
  ⟨Canonical.eq_encode, fun h => h.symm ▸ encodek a⟩

instance : Canonical ℕ := ⟨fun h => Option.some.inj h⟩

instance : Canonical Unit := by
  constructor
  intro n a h
  cases a
  cases n with
  | zero => rfl
  | succ n => simp at h

theorem ofEquiv {α β : Type} [Encodable α] [Canonical α] (e : β ≃ α) :
    @Canonical β (Encodable.ofEquiv α e) := by
  refine @Canonical.mk β (Encodable.ofEquiv α e) ?_
  intro n a h
  rw [decode_ofEquiv] at h
  cases hd : decode (α := α) n with
  | none => simp [hd] at h
  | some b =>
    have hba : e.symm b = a := by simpa only [hd, Option.map_some, Option.some.injEq] using h
    rw [encode_ofEquiv, ← hba, e.apply_symm_apply]
    exact Canonical.eq_encode hd

instance {α : Type} [Encodable α] [Canonical α] {P : α → Prop} [DecidablePred P] :
    Canonical {a : α // P a} := by
  constructor
  intro n a h
  change (decode n).bind _ = some a at h
  cases hd : decode (α := α) n with
  | none => simp [hd] at h
  | some b =>
    have hb : P b := by
      by_contra hb
      simp [hd, hb] at h
    have he : b = a.val := by
      have hp : (⟨b, hb⟩ : Subtype P) = a := by simpa [hd, hb] using h
      exact congrArg Subtype.val hp
    exact (Canonical.eq_encode hd).trans (congrArg encode he)

instance (m : ℕ) : Canonical (Fin m) := ofEquiv Fin.equivSubtype

instance {α β : Type} [Encodable α] [Canonical α] [Encodable β] [Canonical β] :
    Canonical (α ⊕ β) := by
  constructor
  intro n a h
  rw [decode_sum_val] at h
  cases hb : n.bodd
  · cases hd : decode (α := α) n.div2 with
    | none => simp [decodeSum, hb, hd] at h
    | some b =>
      have he : Sum.inl b = a := by simpa [decodeSum, hb, hd] using h
      subst a
      have hc := Canonical.eq_encode hd
      rw [← Nat.bit_bodd_div2 n, hb, hc]
      rfl
  · cases hd : decode (α := β) n.div2 with
    | none => simp [decodeSum, hb, hd] at h
    | some b =>
      have he : Sum.inr b = a := by simpa [decodeSum, hb, hd] using h
      subst a
      have hc := Canonical.eq_encode hd
      rw [← Nat.bit_bodd_div2 n, hb, hc]
      rfl

instance : Canonical PUnit := by
  constructor
  intro n a h
  cases a
  cases n with
  | zero => rfl
  | succ n => simp at h

instance : Canonical Bool := ofEquiv Equiv.boolEquivPUnitSumPUnit

instance {α : Type} {β : α → Type} [Encodable α] [Canonical α] [∀ a, Encodable (β a)]
    [∀ a, Canonical (β a)] : Canonical (Sigma β) := by
  constructor
  intro n a h
  rw [decode_sigma_val] at h
  cases hp : decode (α := α) n.unpair.1 with
  | none => simp [hp] at h
  | some a₀ =>
    cases hq : decode (α := β a₀) n.unpair.2 with
    | none => simp [hp, hq] at h
    | some a₁ =>
      have he : Sigma.mk a₀ a₁ = a := by simpa [hp, hq] using h
      subst a
      rw [← Nat.pair_unpair n, Canonical.eq_encode hp, Canonical.eq_encode hq, encode_sigma_val]

instance {α β : Type} [Encodable α] [Canonical α] [Encodable β] [Canonical β] :
    Canonical (α × β) := ofEquiv (Equiv.sigmaEquivProd α β).symm

instance {α : Type} [Encodable α] [Canonical α] : Canonical (List α) := by
  constructor
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a h
    cases n with
    | zero =>
      have ha : a = [] := by simpa using h.symm
      subst a
      rfl
    | succ n =>
      cases hp : decode (α := α) n.unpair.1 with
      | none => simp only [decode_list_succ, hp] at h; cases h
      | some hd =>
        cases hq : decode (α := List α) n.unpair.2 with
        | none => simp only [decode_list_succ, hp, hq] at h; cases h
        | some tl =>
          have ha : hd :: tl = a := by simpa [hp, hq] using h
          subst a
          have hi := ih n.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le n)) hq
          have hh := Canonical.eq_encode hp
          rw [encode_list_cons, ← hh, ← hi, Nat.pair_unpair]

end Papers.LowTotalDegree.BCSHalting.BaseCodeCanonical
