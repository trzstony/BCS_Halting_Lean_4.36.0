module

public import Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericCodes
public import Mathlib.Logic.Encodable.Pi
import Mathlib.Tactic

/-! Compose validators by the exact encoding rules. The dependent pair
validator can inspect the numeric code of the first component when
choosing the finite bound for the second. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseCodeRecognition

open Primrec Encodable BaseLayoutNumericCodes

abbrev Validator := ℕ → Bool

def Recognizes (P : Validator) (A : Type) [Encodable A] : Prop :=
  ∀ z, P z = true ↔ ∃ a : A, z = encode a

def sum (p q : Validator) : Validator :=
  fun z => bif z.bodd then q z.div2 else p z.div2

def sigma (p : Validator) (q : ℕ → Validator) : Validator :=
  fun z => p z.unpair.1 && q z.unpair.1 z.unpair.2

def prod (p q : Validator) : Validator := sigma p (fun _ => q)

def unit : Validator := fun z => z == 0
def bool : Validator := fun z => decide (z < 2)
def fin (k : ℕ) : Validator := fun z => decide (z < k)

theorem sum_rec {A : Type} [Primcodable A] {p q : A → Validator}
    (hp : Primrec₂ p) (hq : Primrec₂ q) : Primrec₂ (fun a => sum (p a) (q a)) :=
  branch_rec p q hp hq

theorem sigma_rec {A : Type} [Primcodable A] {p : A → Validator} {q : A → ℕ → Validator}
    (hp : Primrec₂ p) (hq : Primrec₂ (fun z : A × ℕ => q z.1 z.2)) :
    Primrec₂ (fun a => sigma (p a) (q a)) :=
  Primrec.and.comp (hp.comp fst (fst.comp (unpair.comp snd)))
    (hq.comp (fst.pair (fst.comp (unpair.comp snd))) (snd.comp (unpair.comp snd)))

theorem prod_rec {A : Type} [Primcodable A] {p q : A → Validator}
    (hp : Primrec₂ p) (hq : Primrec₂ q) : Primrec₂ (fun a => prod (p a) (q a)) :=
  sigma_rec hp (hq.comp (fst.comp fst) snd)

theorem unit_rec : Primrec unit := Primrec.beq.comp .id (const 0)
theorem bool_rec : Primrec bool := (nat_lt.comp .id (const 2)).decide
theorem fin_rec : Primrec₂ fin := (nat_lt.comp snd fst).decide

theorem sum_spec {A B : Type} [Encodable A] [Encodable B] {p q : Validator}
    (hp : Recognizes p A) (hq : Recognizes q B) : Recognizes (sum p q) (A ⊕ B) := by
  intro z
  constructor
  · unfold sum
    rw [← Nat.bit_bodd_div2 z] at ⊢
    simp only [Nat.bodd_bit, Nat.div2_bit]
    cases z.bodd with
    | false =>
      intro h
      obtain ⟨a, ha⟩ := (hp _).1 h
      exact ⟨.inl a, congrArg left ha⟩
    | true =>
      intro h
      obtain ⟨b, hb⟩ := (hq _).1 h
      exact ⟨.inr b, congrArg right hb⟩
  · rintro ⟨a | b, rfl⟩
    · change sum p q (left (encode a)) = _
      simpa [sum] using (hp _).2 ⟨a, rfl⟩
    · change sum p q (right (encode b)) = _
      simpa [sum] using (hq _).2 ⟨b, rfl⟩

theorem sigma_spec {A : Type} [Encodable A] {B : A → Type} [∀ a, Encodable (B a)]
    {p : Validator} {q : ℕ → Validator} (hp : Recognizes p A)
    (hq : ∀ a, Recognizes (q (encode a)) (B a)) :
    Recognizes (sigma p q) (Sigma B) := by
  intro z
  constructor
  · intro h
    simp only [sigma, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := (hp _).1 h.1
    obtain ⟨b, hb⟩ := (hq a _).1 (ha ▸ h.2)
    exact ⟨⟨a, b⟩, by rw [← Nat.pair_unpair z, encode_sigma_val, ha, hb]⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    simp only [encode_sigma_val, sigma, Nat.unpair_pair, Bool.and_eq_true]
    exact ⟨(hp _).2 ⟨a, rfl⟩, (hq a _).2 ⟨b, rfl⟩⟩

theorem transfer {A B : Type} [Encodable A] [Encodable B] {P : Validator}
    (e : A ≃ B) (he : ∀ a, encode a = encode (e a)) (hP : Recognizes P B) :
    Recognizes P A := by
  intro z
  rw [hP z]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨e.symm b, by rw [he, e.apply_symm_apply]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨e a, he a⟩

theorem prod_spec {A B : Type} [Encodable A] [Encodable B] {p q : Validator}
    (hp : Recognizes p A) (hq : Recognizes q B) : Recognizes (prod p q) (A × B) :=
  transfer (Equiv.sigmaEquivProd A B).symm (fun _ => rfl) (sigma_spec hp (fun _ => hq))

theorem subtype_spec {A : Type} [Encodable A] {P : A → Prop} [DecidablePred P]
    {p q : Validator} (hp : Recognizes p A) (hq : ∀ a, q (encode a) = true ↔ P a) :
    Recognizes (fun z => p z && q z) {a : A // P a} := by
  intro z
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨hp', hq'⟩
    obtain ⟨a, rfl⟩ := (hp _).1 hp'
    exact ⟨⟨a, (hq _).1 hq'⟩, rfl⟩
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨(hp _).2 ⟨a, rfl⟩, (hq _).2 ha⟩

theorem unit_spec : Recognizes unit Unit := by
  intro z
  simp only [unit, beq_iff_eq]
  exact ⟨fun h => ⟨(), h⟩, fun ⟨u, h⟩ => by cases u; exact h⟩

theorem fin_spec (k : ℕ) : Recognizes (fin k) (Fin k) := by
  intro z
  simp only [fin, decide_eq_true_eq]
  exact ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩

theorem bool_spec : Recognizes bool Bool := by
  intro z
  simp only [bool, decide_eq_true_eq]
  constructor
  · intro hz
    obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨a, rfl⟩
    cases a <;> decide

def finiteCodes {A : Type} [Fintype A] [Encodable A] : List ℕ :=
  (sortedUniv A).map encode

theorem finiteCodes_spec (A : Type) [Fintype A] [Encodable A] :
    Recognizes (fun n => (finiteCodes (A := A)).contains n) A := by
  intro n
  simp [finiteCodes, eq_comm]

end Papers.LowTotalDegree.BCSHalting.BaseCodeRecognition
