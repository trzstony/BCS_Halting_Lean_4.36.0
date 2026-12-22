import GadgetFinalEmitter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.Nat.Bits

/-! Generic handoff from an upstream framed name alphabet to the numeric
gadget compiler. Pairing the bit length with the value protects empty names
and all zero padding; no global registry or equality search is needed. -/
set_option autoImplicit false

namespace HaltingLCS.NativeLocalTemplates

open Turing.MultiTapeTM ComputableInPolyTime

def bitsName (w : List Bool) : ℕ := Nat.pair w.length (ofBits w)

theorem bitsName_inj : Function.Injective bitsName := by
  intro a b h
  simp only [bitsName, Nat.pair_eq_pair] at h
  obtain ⟨hl,hv⟩ := h
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      change Nat.bit x (ofBits a) = Nat.bit y (ofBits b) at hv
      have hxy := congrArg (fun k : ℕ => k.testBit 0) hv
      have hab := congrArg Nat.div2 hv
      simp only [Nat.testBit_bit_zero] at hxy
      simp only [Nat.div2_bit] at hab
      rw [hxy, ih (by simpa using hl) hab]

theorem bitsName_polytime : ComputableInPolyTime bitsName encBits encNat :=
  gadgetPair (unary_to_binary.comp length_bits) bitsToNat

variable {A : Type} (enc : A ↪ List Bool)

def numericName (a : A) : ℕ := bitsName (frame (enc a))

theorem numericName_inj : Function.Injective (numericName enc) :=
  bitsName_inj.comp (frame_injective.comp enc.injective)

theorem numericName_polytime : ComputableInPolyTime (numericName enc) enc encNat :=
  bitsName_polytime.comp (bitsFrame enc)

abbrev EncodedWord (A : Type) := List (A × Bool)
abbrev EncodedWeighted (A : Type) := EncodedWord A × Weight
abbrev EncodedInput (A : Type) := List (EncodedWeighted A) × EncodedWord A

def encSourceLetter : (A × Bool) ↪ List Bool := encPair enc encBool
def encSourceWord : EncodedWord A ↪ List Bool := encList (encSourceLetter enc)
def encSourceWeighted : EncodedWeighted A ↪ List Bool := encPair (encSourceWord enc) encMass
def encSourceInput : EncodedInput A ↪ List Bool := encPair
  (encList (encSourceWeighted enc)) (encSourceWord enc)

def digitizeLetter (x : A × Bool) : ℕ × Bool := (numericName enc x.1, x.2)
def digitizeWord (x : EncodedWord A) : List (ℕ × Bool) := x.map (digitizeLetter enc)
def digitize (x : EncodedInput A) : SignedInput :=
  (x.1.map fun y => (digitizeWord enc y.1, y.2), digitizeWord enc x.2)

theorem digitizeLetter_inj : Function.Injective (digitizeLetter enc) := by
  intro a b h
  exact Prod.ext (numericName_inj enc (congrArg Prod.fst h)) (congrArg (fun x : ℕ × Bool => x.2) h)

theorem digitizeLetter_polytime :
    ComputableInPolyTime (digitizeLetter enc) (encSourceLetter enc) encSignedLetter :=
  ((numericName_polytime enc).comp (fst enc encBool)).prod (snd enc encBool)

theorem digitizeWord_polytime :
    ComputableInPolyTime (digitizeWord enc) (encSourceWord enc) encSignedWord :=
  mapWithInput id' ((digitizeLetter_polytime enc).comp (snd (encSourceWord enc) (encSourceLetter enc)))

theorem digitize_polytime :
    ComputableInPolyTime (digitize enc) (encSourceInput enc) encSignedInput := by
  have h : ComputableInPolyTime (id : EncodedInput A → EncodedInput A) (encSourceInput enc)
      (encSourceInput enc) := id'
  have hy := snd (encSourceInput enc) (encSourceWeighted enc)
  exact (mapWithInput h.fst' (((digitizeWord_polytime enc).comp hy.fst').prod hy.snd')).prod
    ((digitizeWord_polytime enc).comp h.snd')

def compileEncodedFinal (L k : ℕ) (x : EncodedInput A) :=
  compileFinal L k (digitize enc x)

theorem compileEncodedFinal_polytime (L k : ℕ) :
    ComputableInPolyTime (compileEncodedFinal enc L k) (encSourceInput enc)
      (encList HaltingLCS.NativeRowEmitter.finalEncoding) :=
  (compileFinal_polytime L k).comp (digitize_polytime enc)

end HaltingLCS.NativeLocalTemplates
