module

public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORNative
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.List.Induction
import Mathlib.Tactic

/-! Typed projection rows enter the existing native folded XOR backend.
Question words are encoded with a leading sentinel, so even arbitrary variable
length words, including leading zeros and the empty word, are kept distinct. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeRows

open Turing.MultiTapeTM ComputableInPolyTime Cslib.BitString
open BCSHalting.ThreePlayerXORNative

abbrev Column := Fin 4 → Bool
abbrev Row := List Bool × List Bool × Column × ℕ

noncomputable def rowEncoding : Row ↪ List Bool :=
  encPair encBits (encPair encBits (encPair (encPi encBool) encNat))

def edgeEncoding : Edge ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat encNat))

def nativeQuestionEncoding : Question ↪ List Bool :=
  encPair (encList encNat) encNat

def nativeSignedRowEncoding : SignedRow ↪ List Bool :=
  encPair (encPair nativeQuestionEncoding (encPair nativeQuestionEncoding nativeQuestionEncoding))
    encIntBin

def nativeOutputEncoding : NormalizedWire ↪ List Bool :=
  encPair (encList nativeSignedRowEncoding) encNat

def wordCode (w : List Bool) : ℕ := binaryValue (true :: w)

private theorem wordCode_eq (w : List Bool) : wordCode w = 2 ^ w.length + binaryValue w := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
      have he : wordCode (w ++ [b]) = 2 * wordCode w + b.toNat := by
        unfold wordCode
        exact binaryValue_snoc (true :: w) b
      rw [he, ih, binaryValue_snoc, List.length_append, List.length_singleton, pow_succ]
      ring

theorem wordCode_injective : Function.Injective wordCode := by
  intro u v h
  have hLo (w : List Bool) : 2 ^ w.length ≤ wordCode w := by
    exact wordCode_eq w ▸ Nat.le_add_right _ _
  have hHi (w : List Bool) : wordCode w < 2 ^ (w.length + 1) :=
    binaryValue_lt_two_pow (true :: w)
  have hlen : u.length = v.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hu | hv
    · have he := (hHi u).trans_le (Nat.pow_le_pow_right (by decide) (by omega : u.length + 1 ≤
        v.length))
      exact (Nat.not_lt_of_ge (hLo v)) (h ▸ he)
    · have he := (hHi v).trans_le (Nat.pow_le_pow_right (by decide) (by omega : v.length + 1 ≤
        u.length))
      exact (Nat.not_lt_of_ge (hLo u)) (h.symm ▸ he)
  have he := binaryValue_injective_of_length_eq
    (show (true :: u).length = (true :: v).length by simp [hlen]) h
  exact (List.cons.inj he).2

theorem wordCode_polytime : ComputableInPolyTime wordCode encBits encNat :=
  bitsBinaryValue.comp (bitsAppend (.const [true]) id')

def columnCode (c : Column) : ℕ := binaryValue (List.ofFn c)

theorem columnCode_injective : Function.Injective columnCode := by
  intro a b h
  exact List.ofFn_injective (binaryValue_injective_of_length_eq (by simp) h)

theorem columnCode_polytime : ComputableInPolyTime columnCode (encPi encBool) encNat :=
  of_finite columnCode

def encodeRow (p : Row) : Edge :=
  (wordCode p.1, wordCode p.2.1, columnCode p.2.2.1, p.2.2.2)

theorem encodeRow_injective : Function.Injective encodeRow := by
  rintro ⟨a, b, c, n⟩ ⟨a', b', c', n'⟩ h
  simp only [encodeRow, Prod.mk.injEq] at h
  obtain ⟨ha, hb, hc, hn⟩ := h
  exact Prod.ext (wordCode_injective ha)
    (Prod.ext (wordCode_injective hb) (Prod.ext (columnCode_injective hc) hn))

theorem encodeRow_polytime : ComputableInPolyTime encodeRow rowEncoding edgeEncoding := by
  unfold encodeRow rowEncoding edgeEncoding
  exact (wordCode_polytime.comp (by fun_prop)).prod
    ((wordCode_polytime.comp (by fun_prop)).prod
      ((columnCode_polytime.comp (by fun_prop)).prod (by fun_prop)))

def foldWire (k : ℕ) (kernel : List KernelRow) (p : List Row) : NormalizedWire :=
  normalizedWire k kernel (p.map encodeRow)

theorem foldWire_polytime (k : ℕ) (kernel : List KernelRow) :
    ComputableInPolyTime (foldWire k kernel) (encList rowEncoding) nativeOutputEncoding :=
  (normalizedWire_polytime k kernel).comp (map encodeRow_polytime)

end Papers.LowTotalDegree.ProjectionPCPFoldNativeRows
