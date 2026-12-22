module

public import Papers.LowTotalDegree.BCSHalting.BaseCertificateNumericRecognition
import Mathlib.Tactic

/-! A terminating exact search on the numeric candidate bytes. Because
the predicates agree on every Nat code, the selected minimum and hence
the certificate length are exactly the existing typed ones. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseCertificateNumericMinSearch

open Encodable Primrec BaseNormalClosureCertificate
open BaseCodeRecognition BaseCodeCanonical BaseCertificateNumericRecognition
open BaseCertificateNumericTransport

def lengthOfFirst (f : ℕ → Bool) (h : ∃ n, f n = true) : ℕ :=
  ((decode (α := Raw) (Nat.find h)).getD []).length

theorem lengthOfFirst_computable {A : Type} [Primcodable A] (f : A → ℕ → Bool)
    (hf : Computable₂ f) (h : ∀ a, ∃ n, f a n = true) :
    Computable fun a => lengthOfFirst (f a) (h a) := by
  have hi : Computable fun a => Nat.find (h a) := by
    have hc : Computable (fun z : A × ℕ => decide (f z.1 z.2 = true)) :=
      Computable.of_eq (f := fun z : A × ℕ => f z.1 z.2) hf (fun _ => by simp)
    exact Computable.find hc.computablePred h
  have hd : Primrec fun n : ℕ => ((decode (α := Raw) n).getD []).length :=
    list_length.comp (option_getD.comp Primrec.decode (const []))
  exact hd.to_comp.comp hi

theorem lengthOfFirst_eq {V C : Type} [Encodable V] [Encodable C] [Canonical V] [Canonical C]
    [DecidableEq V] {p q : Validator} (hp : Recognizes p V) (hq : Recognizes q C)
    (R : C → FreeGroup V) (S : ℕ → FreeGroup ℕ)
    (hS : ∀ c, S (encode c) = FreeGroup.map encode (R c)) (w : FreeGroup V)
    (hw : ∃ n, checked p q S (FreeGroup.map encode w) n = true)
    (hmem : w ∈ Subgroup.normalClosure (Set.range R)) :
    lengthOfFirst (checked p q S (FreeGroup.map encode w)) hw =
      (findCertificate R w hmem).length := by
  let he := exists_certificateAt R hmem
  have hm : Nat.find hw = Nat.find he := by
    apply le_antisymm
    · apply Nat.find_min' hw
      rw [checked_exact hp hq R S hS w]
      exact Nat.find_spec he
    · apply Nat.find_min' he
      rw [← checked_exact hp hq R S hS w]
      exact Nat.find_spec hw
  let k : ℕ := Nat.find he
  have hk : certificateAt R w k = true := Nat.find_spec he
  have hsome : ∃ a : RawCertificate V C, decode k = some a := by
    cases h : decode (α := RawCertificate V C) k with
    | none =>
      have hf : certificateAt R w k = false := by
        unfold certificateAt
        rw [h]
      rw [hf] at hk
      exact Bool.noConfusion hk
    | some a => exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hsome
  have hx : k = encode a := Canonical.eq_encode ha
  have hz : decode (α := Raw) k = some (codeRaw a) := by
    rw [hx, ← codeRaw_encode a, encodek]
  change (((decode (α := Raw) (Nat.find hw)).getD []).length) =
    (((decode (α := RawCertificate V C) k).getD []).interpret.length)
  rw [show Nat.find hw = k from hm, hz, ha]
  simp only [Option.getD_some, RawCertificate.interpret, codeRaw, List.length_map]

end Papers.LowTotalDegree.BCSHalting.BaseCertificateNumericMinSearch
