import NativePointTables
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import Mathlib.Tactic

/-! Native §4 coefficient-word rows. Each width-e point and dual-mask
pair remains one occurrence and emits the evaluations on 1,t,…,t^(d-1).
The chosen basis for the encoded field is the residue power basis. -/

namespace HaltingLCS.NativeFieldMasks

open Papers.LowTotalDegree.Tuple
open Turing.MultiTapeTM ComputableInPolyTime

abbrev FieldWords := List Bool × List Bool
abbrev PowerInput := ℕ × FieldWords
def fieldWordsEncoding : FieldWords ↪ List Bool := encPair encBits encBits
def powerEncoding : PowerInput ↪ List Bool := encPair encUnary fieldWordsEncoding

def oneWord (e : ℕ) : List Bool := (List.range e).map fun j => j == 0

theorem oneWord_polytime : ComputableInPolyTime oneWord encUnary encBits := by
  unfold oneWord
  apply mapToBitsWithInput (enc := encUnary) range
  exact (snd encUnary encUnary).beq (const 0)

def nextPower (mt : FieldWords) (a : List Bool) : List Bool :=
  nativeBinaryFieldMul (mt.1, a, mt.2)

theorem nextPower_polytime :
    ComputableInPolyTime (fun p : FieldWords × List Bool => nextPower p.1 p.2)
      (encPair fieldWordsEncoding encBits) encBits := by
  have h := fst fieldWordsEncoding encBits
  have hm := (fst encBits encBits).comp h
  have ht := (snd encBits encBits).comp h
  exact nativeBinaryFieldMul_polytime.comp (hm.prod ((snd fieldWordsEncoding encBits).prod ht))

def powerWord (p : PowerInput) : List Bool :=
  (nextPower p.2)^[p.1] (oneWord p.2.2.length)

theorem powerWord_polytime : ComputableInPolyTime powerWord powerEncoding encBits := by
  have hm := snd encUnary fieldWordsEncoding
  have hn := fst encUnary fieldWordsEncoding
  have ht := (snd encBits encBits).comp hm
  have hi := oneWord_polytime.comp (length_bits_comp ht)
  exact iterateWith_of_bounded_growth hm hn hi nextPower_polytime
    (growth := fun _ => 0) (polyBounded (const 0)) (fun p a => by
      simpa only [encBits_apply, Nat.add_zero, nextPower, nativeBinaryFieldMul] using
        List.length_take_le a.length
          (nativeBinaryReduction ((a.length, a.length + 1),
            (p.2.1, nativeBinaryConvolution (a, p.2.2)))))

theorem oneWord_residueOne (e : ℕ) :
    oneWord e = residueBoolWord (residueOne (ZMod 2) e) := by
  apply List.ext_getElem
  · simp [oneWord, residueBoolWord]
  · intro i hi hj
    have hi' : i < e := by simpa [oneWord] using hi
    simp only [oneWord, residueBoolWord, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change (i == 0) = decide ((Vector.ofFn (fun j : Fin e =>
      if j.val = 0 then (1 : ZMod 2) else 0))[i]'hi' = 1)
    rw [Vector.getElem_ofFn]
    by_cases h : i = 0 <;> simp [h]

def residuePower {e : ℕ} (modulus : Vector (ZMod 2) (e + 1)) (t : Vector (ZMod 2) e)
    (j : ℕ) : Vector (ZMod 2) e :=
  (fun a => residueMul modulus a t)^[j] (residueOne (ZMod 2) e)

theorem powerWord_exact {e : ℕ} (modulus : Vector (ZMod 2) (e + 1)) (t : Vector (ZMod 2) e) (j : ℕ) :
    powerWord (j, residueBoolWord modulus, residueBoolWord t) =
      residueBoolWord (residuePower modulus t j) := by
  have ht : (residueBoolWord t).length = e := by simp [residueBoolWord]
  induction j with
  | zero => simpa [powerWord, residuePower, ht] using oneWord_residueOne e
  | succ j ih =>
    unfold powerWord residuePower at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact nativeBinaryFieldMul_exact modulus _ t

abbrev DetectorInput := ℕ × List Bool × List Bool × List Bool
def detectorEncoding : DetectorInput ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encBits encBits))

/-- Encoded list of evaluations of one coefficient-dual mask on the
first d powers of the sampled field element. -/
def detectorWord (p : DetectorInput) : List Bool :=
  (List.range p.1).map fun j =>
    Cslib.BitString.listDot (powerWord (j, p.2.1, p.2.2.1)) p.2.2.2

theorem detectorWord_polytime : ComputableInPolyTime detectorWord detectorEncoding encBits := by
  unfold detectorWord
  apply mapToBitsWithInput (enc := encUnary)
  · exact range.comp (fst encUnary (encPair encBits (encPair encBits encBits)))
  · let ec := detectorEncoding
    have hp := fst ec encUnary
    have hcap := (snd encUnary (encPair encBits (encPair encBits encBits))).comp hp
    have hm := (fst encBits (encPair encBits encBits)).comp hcap
    have hrest := (snd encBits (encPair encBits encBits)).comp hcap
    have ht := (fst encBits encBits).comp hrest
    have hdual := (snd encBits encBits).comp hrest
    have hi := snd ec encUnary
    exact bitsListDot (powerWord_polytime.comp (hi.prod (hm.prod ht))) hdual

theorem detectorWord_exact {d e : ℕ} (modulus : Vector (ZMod 2) (e + 1))
    (t : Vector (ZMod 2) e) (dual : List Bool) :
    detectorWord (d, residueBoolWord modulus, residueBoolWord t, dual) =
      (List.range d).map fun j => Cslib.BitString.listDot (residueBoolWord (residuePower modulus t j)) dual := by
  simp [detectorWord, powerWord_exact]

end HaltingLCS.NativeFieldMasks

#print axioms HaltingLCS.NativeFieldMasks.powerWord_polytime
#print axioms HaltingLCS.NativeFieldMasks.powerWord_exact
#print axioms HaltingLCS.NativeFieldMasks.detectorWord_polytime
#print axioms HaltingLCS.NativeFieldMasks.detectorWord_exact
