module

public import Papers.LowTotalDegree.BCSHalting.BaseCertificateSearch
import Mathlib.Tactic

/-! Replacing a typed letter by its existing numeric code neither changes
the raw certificate's Nat index nor the validity of that certificate.
Recognizing which numeric raw certificates lift is a separate check. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseCertificateNumericTransport

open Encodable BaseNormalClosureCertificate

variable {V C : Type} [Encodable V] [Encodable C]

def codeWord (l : List (V × Bool)) : List (ℕ × Bool) :=
  l.map fun p => (encode p.1, p.2)

def codeRaw (L : RawCertificate V C) : RawCertificate ℕ ℕ :=
  L.map fun p => (codeWord p.1, encode p.2.1, p.2.2)

theorem codeWord_encode (l : List (V × Bool)) : encode (codeWord l) = encode l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨x, b⟩
    change encode ((encode x, b) :: codeWord xs) = _
    rw [encode_list_cons, encode_list_cons, ih]
    rfl

theorem codeRaw_encode (L : RawCertificate V C) : encode (codeRaw L) = encode L := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨v, k, b⟩
    change encode ((codeWord v, encode k, b) :: codeRaw ps) = _
    simp only [encode_list_cons, encode_prod_val, encode_nat, codeWord_encode, ih]

theorem interpret_codeRaw (R : C → FreeGroup V) (S : ℕ → FreeGroup ℕ)
    (hS : ∀ c, S (encode c) = FreeGroup.map encode (R c)) (L : RawCertificate V C) :
    eval S (codeRaw L).interpret = FreeGroup.map encode (eval R L.interpret) := by
  induction L with
  | nil => simp [codeRaw, RawCertificate.interpret, eval]
  | cons p ps ih =>
    rcases p with ⟨v, k, b⟩
    change Letter.eval S ⟨FreeGroup.mk (codeWord v), encode k, b⟩ *
      eval S (codeRaw ps).interpret =
        FreeGroup.map encode
          (Letter.eval R ⟨FreeGroup.mk v, k, b⟩ * eval R (RawCertificate.interpret ps))
    rw [ih, map_mul]
    congr 1
    have hv : FreeGroup.mk (codeWord v) = FreeGroup.map encode (FreeGroup.mk v) := rfl
    cases b <;> simp [Letter.eval, hv, hS, FreeGroup.invRev, List.map_reverse, List.map_map,
      Function.comp_def]

theorem certificateAt_codeRaw [DecidableEq V] (R : C → FreeGroup V) (S : ℕ → FreeGroup ℕ)
    (hS : ∀ c, S (encode c) = FreeGroup.map encode (R c)) (L : RawCertificate V C)
    (w : FreeGroup V) :
    certificateAt S (FreeGroup.map encode w) (encode L) = certificateAt R w (encode L) := by
  have hD : decode (α := RawCertificate ℕ ℕ) (encode L) = some (codeRaw L) := by
    rw [← codeRaw_encode L, encodek]
  simp only [certificateAt, hD, encodek, interpret_codeRaw R S hS L,
    (FreeGroup.map_injective (encode_injective (α := V))).eq_iff]

end Papers.LowTotalDegree.BCSHalting.BaseCertificateNumericTransport
