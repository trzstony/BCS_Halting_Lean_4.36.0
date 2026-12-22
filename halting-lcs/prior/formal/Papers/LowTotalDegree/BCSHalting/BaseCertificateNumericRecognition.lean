module

public import Papers.LowTotalDegree.BCSHalting.BaseCodeRecognition
public import Papers.LowTotalDegree.BCSHalting.BaseCodeCanonical
public import Papers.LowTotalDegree.BCSHalting.BaseCertificateNumericTransport
public import Papers.LowTotalDegree.BCSHalting.BaseCertificateComputability
public import Papers.LowTotalDegree.BCSHalting.ComputableListMap
import Mathlib.Tactic

/-! Exact certificate recognition on natural-number bytes, including
rejection of all decoded numeric candidates whose generator or relator
codes are outside the actual dependent alphabets. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseCertificateNumericRecognition

open Primrec Encodable BaseNormalClosureCertificate
open BaseCertificateNumericTransport BaseCodeRecognition BaseCodeCanonical

abbrev Raw := RawCertificate ℕ ℕ
abbrev Word := BaseCertificateComputability.Word ℕ

def validWord (p : Validator) (w : Word) : Bool := w.all fun x => p x.1

def valid (p q : Validator) (L : Raw) : Bool :=
  L.all fun x => (q x.2.1) && validWord p x.1

theorem validWord_rec {A : Type} [Primcodable A] {p : A → Validator} (hp : Primrec₂ p) :
    Primrec₂ fun a w => validWord (p a) w :=
  list_all snd (hp.comp (fst.comp fst) (fst.comp snd)).to₂

theorem valid_rec {A : Type} [Primcodable A] {p q : A → Validator}
    (hp : Primrec₂ p) (hq : Primrec₂ q) :
    Primrec₂ fun a L => valid (p a) (q a) L :=
  list_all snd (Primrec.and.comp (hq.comp (fst.comp fst) (fst.comp (snd.comp snd)))
    ((validWord_rec hp).comp (fst.comp fst) (fst.comp snd))).to₂

theorem validWord_spec {V : Type} [Encodable V] {p : Validator} (hp : Recognizes p V)
    (w : Word) : validWord p w = true ↔ ∃ v : List (V × Bool), w = codeWord v := by
  induction w with
  | nil => simp [validWord, codeWord]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    constructor
    · intro h
      simp only [validWord, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨v, rfl⟩ := (hp i).1 h.1
      obtain ⟨l, rfl⟩ := ih.1 h.2
      exact ⟨(v, b) :: l, rfl⟩
    · rintro ⟨l, h⟩
      cases l with
      | nil => simp [codeWord] at h
      | cons a l =>
        rcases a with ⟨v, b'⟩
        change (i, b) :: w = (encode v, b') :: codeWord l at h
        obtain ⟨h₁, h₂⟩ := List.cons.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
        simp only [validWord, List.all_cons, Bool.and_eq_true]
        exact ⟨(hp _).2 ⟨v, rfl⟩, ih.2 ⟨l, h₂⟩⟩

theorem valid_spec {V C : Type} [Encodable V] [Encodable C] {p q : Validator}
    (hp : Recognizes p V) (hq : Recognizes q C) (L : Raw) :
    valid p q L = true ↔ ∃ T : RawCertificate V C, L = codeRaw T := by
  induction L with
  | nil => simp [valid, codeRaw]
  | cons x L ih =>
    obtain ⟨w, c, b⟩ := x
    constructor
    · intro h
      simp only [valid, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨k, rfl⟩ := (hq c).1 h.1.1
      obtain ⟨v, rfl⟩ := (validWord_spec hp w).1 h.1.2
      obtain ⟨T, rfl⟩ := ih.1 h.2
      exact ⟨(v, k, b) :: T, rfl⟩
    · rintro ⟨T, h⟩
      cases T with
      | nil => simp [codeRaw] at h
      | cons a T =>
        rcases a with ⟨v, k, b'⟩
        change (w, c, b) :: L = (codeWord v, encode k, b') :: codeRaw T at h
        obtain ⟨h₁, h₂⟩ := List.cons.inj h
        obtain ⟨rfl, h₃⟩ := Prod.mk.inj h₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₃
        simp only [valid, List.all_cons, Bool.and_eq_true]
        exact ⟨⟨(hq _).2 ⟨k, rfl⟩, (validWord_spec hp _).2 ⟨v, rfl⟩⟩, ih.2 ⟨T, h₂⟩⟩

def checked (p q : Validator) (S : ℕ → FreeGroup ℕ) (w : FreeGroup ℕ) (n : ℕ) : Bool :=
  match decode (α := Raw) n with
  | none => false
  | some L => valid p q L && decide (eval S L.interpret = w)

theorem checked_exact {V C : Type} [Encodable V] [Encodable C] [Canonical V] [Canonical C]
    [DecidableEq V] {p q : Validator} (hp : Recognizes p V) (hq : Recognizes q C)
    (R : C → FreeGroup V) (S : ℕ → FreeGroup ℕ)
    (hS : ∀ c, S (encode c) = FreeGroup.map encode (R c)) (w : FreeGroup V) (n : ℕ) :
    checked p q S (FreeGroup.map encode w) n = certificateAt R w n := by
  cases hd : decode (α := RawCertificate V C) n with
  | none =>
    cases hc : decode (α := Raw) n with
    | none => simp [checked, certificateAt, hc, hd]
    | some T =>
      simp only [checked, certificateAt, hd, hc, Bool.and_eq_false_imp]
      intro hP
      obtain ⟨L, rfl⟩ := (valid_spec hp hq T).1 hP
      have hE : n = encode L := (Canonical.eq_encode hc).trans (codeRaw_encode L)
      rw [hE, encodek] at hd
      contradiction
  | some L =>
    have he := Canonical.eq_encode hd
    subst n
    have hD : decode (α := Raw) (encode L) = some (codeRaw L) := by
      rw [← codeRaw_encode L, encodek]
    have hv := (valid_spec hp hq _).2 ⟨L, rfl⟩
    simp only [checked, hD, hv, Bool.true_and, certificateAt, encodek,
      interpret_codeRaw R S hS L, (FreeGroup.map_injective (encode_injective (α := V))).eq_iff]

private def appendFactor (z : (Word × Bool) × Word) : Word :=
  z.1.1 ++ (if z.1.2 then FreeGroup.invRev z.2 else z.2) ++ FreeGroup.invRev z.1.1

private theorem appendFactor_rec : Primrec appendFactor :=
  list_append.comp
    (list_append.comp (fst.comp fst)
      (Primrec.ite (Primrec.eq.comp (snd.comp fst) (const true))
        (BaseCertificateComputability.invRev_rec.comp snd) snd))
    (BaseCertificateComputability.invRev_rec.comp (fst.comp fst))

private theorem validWord_computable {A : Type} [Primcodable A] (p : A → Validator)
    (hp : Computable₂ p) : Computable₂ (fun a => validWord (p a)) := by
  let X := A × Word
  let Y := X × (ℕ × Bool)
  have hA : Computable (fun z : Y => z.1.1) := Computable.fst.comp Computable.fst
  have hV : Computable (fun z : Y => z.2.1) := Computable.fst.comp Computable.snd
  have hP : Computable₂ (fun (z : X) (x : ℕ × Bool) => p z.1 x.1) := (hp.comp hA hV).to₂
  have hMap := ComputableListMap.list_map (fun z : X => z.2)
    (fun z x => p z.1 x.1) (0, false) Computable.snd hP
  have hAll : Primrec fun l : List Bool => l.all id := list_all .id snd.to₂
  have hRun : Computable fun z : X => (z.2.map (fun x => p z.1 x.1)).all id :=
    hAll.to_comp.comp hMap
  refine hRun.of_eq ?_
  intro z
  simp only [validWord, List.all_map, Function.id_comp]

private theorem valid_computable {A : Type} [Primcodable A] (p q : A → Validator)
    (hp : Computable₂ p) (hq : Computable₂ q) :
    Computable₂ (fun a => valid (p a) (q a)) := by
  let X := A × Raw
  let Y := X × (Word × ℕ × Bool)
  have hA : Computable (fun z : Y => z.1.1) := Computable.fst.comp Computable.fst
  have hC : Computable (fun z : Y => z.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hW : Computable (fun z : Y => z.2.1) := Computable.fst.comp Computable.snd
  have hQ : Computable (fun z : Y => q z.1.1 z.2.2.1) := hq.comp hA hC
  have hP : Computable (fun z : Y => validWord (p z.1.1) z.2.1) :=
    (validWord_computable p hp).comp hA hW
  have hT : Computable₂ (fun (z : X) (x : Word × ℕ × Bool) =>
      q z.1 x.2.1 && validWord (p z.1) x.1) :=
    (Primrec.and.to_comp.comp hQ hP).to₂
  have hMap := ComputableListMap.list_map (fun z : X => z.2)
    (fun z x => q z.1 x.2.1 && validWord (p z.1) x.1) ([], 0, false) Computable.snd hT
  have hAll : Primrec fun l : List Bool => l.all id := list_all .id snd.to₂
  have hRun : Computable fun z : X =>
      (z.2.map (fun x => q z.1 x.2.1 && validWord (p z.1) x.1)).all id :=
    hAll.to_comp.comp hMap
  refine hRun.of_eq ?_
  intro z
  simp only [valid, List.all_map, Function.id_comp]

private theorem factor_computable {A : Type} [Primcodable A] (S : A → ℕ → Word)
    (hS : Computable₂ S) :
    Computable₂ (fun a => BaseCertificateComputability.factor (S a)) := by
  let X := A × (Word × ℕ × Bool)
  have hA : Computable fun z : X => (z.2.1, z.2.2.2) :=
    (Computable.fst.comp Computable.snd).pair
      (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hB : Computable fun z : X => S z.1 z.2.2.1 :=
    hS.comp Computable.fst (Computable.fst.comp (Computable.snd.comp Computable.snd))
  exact appendFactor_rec.to_comp.comp (hA.pair hB)

private theorem factors_computable {A : Type} [Primcodable A] (S : A → ℕ → Word)
    (hS : Computable₂ S) :
    Computable₂ fun a (L : Raw) => L.flatMap (BaseCertificateComputability.factor (S a)) := by
  let X := A × Raw
  let Y := X × (Word × ℕ × Bool)
  have hA : Computable (fun z : Y => z.1.1) := Computable.fst.comp Computable.fst
  have hX : Computable (fun z : Y => z.2) := Computable.snd
  have hF : Computable₂ (fun (z : X) (x : Word × ℕ × Bool) =>
      BaseCertificateComputability.factor (S z.1) x) :=
    ((factor_computable S hS).comp hA hX).to₂
  have h := ComputableListMap.list_map (fun z : X => z.2)
    (fun z => BaseCertificateComputability.factor (S z.1)) ([], 0, false) Computable.snd hF
  exact Primrec.list_flatten.to_comp.comp h

theorem checked_computable {A : Type} [Primcodable A] (p q : A → Validator)
    (S : A → ℕ → Word) (w : A → Word) (hp : Computable₂ p) (hq : Computable₂ q)
    (hS : Computable₂ S) (hw : Computable w) :
    Computable₂ fun a => checked (p a) (q a) (fun i => FreeGroup.mk (S a i))
      (FreeGroup.mk (w a)) := by
  let X := A × ℕ
  let read := fun z : X => (decode (α := Raw) z.2).getD []
  have hRead : Primrec read := option_getD.comp (Primrec.decode.comp snd) (const [])
  have hSome : Primrec fun z : X => (decode (α := Raw) z.2).isSome :=
    option_isSome.comp (Primrec.decode.comp snd)
  have hK := (factors_computable S hS).comp Computable.fst hRead.to_comp
  have hEq := BaseCertificateComputability.freeEq_rec.to_comp.comp
    hK (hw.comp Computable.fst)
  have hValid := valid_computable p q hp hq
  have hBoth := Primrec.and.to_comp.comp (hValid.comp Computable.fst hRead.to_comp) hEq
  refine (Primrec.and.to_comp.comp hSome.to_comp hBoth).of_eq ?_
  intro z
  cases h : decode (α := Raw) z.2 with
  | none => simp [checked, h]
  | some L =>
    simp only [checked, h, read, Option.isSome_some, Option.getD_some, Bool.true_and]
    rw [BaseCertificateComputability.mk_flatMap_factor]


end Papers.LowTotalDegree.BCSHalting.BaseCertificateNumericRecognition
