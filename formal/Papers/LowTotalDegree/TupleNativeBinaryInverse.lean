module

public import Papers.LowTotalDegree.TupleNativeBinaryEnumeration
import Mathlib.Tactic

/-! The original first-hit inverse search and division on serialized words,
with the coefficient-count budget derived from the unary public layout. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

theorem residueBoolWord_injective (e : ℕ) :
    Function.Injective (@residueBoolWord e) := by
  intro v w h
  apply Vector.ext
  intro i hi
  have hbit : Function.Injective nativeFieldBit := by decide
  apply hbit
  change nativeFieldBit (v.get ⟨i, hi⟩) = nativeFieldBit (w.get ⟨i, hi⟩)
  have hv := congrArg (fun l : List Bool => l.getD i false) h
  simpa only [residueBoolWord_getD, residueCoeff, dite_eq_left hi] using hv

def nativeBinaryOne (e : ℕ) : List Bool := (List.range e).map fun i => i == 0

theorem nativeBinaryOne_polytime :
    ComputableInPolyTime nativeBinaryOne encUnary encBits := by
  unfold nativeBinaryOne
  apply ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
  · fun_prop
  · fun_prop

theorem nativeBinaryOne_eq_residueBoolWord (e : ℕ) :
    nativeBinaryOne e = residueBoolWord (residueOne (ZMod 2) e) := by
  apply List.ext_getElem (by simp [nativeBinaryOne, residueBoolWord])
  intro i hi hi'
  have hlt : i < e := by simpa [nativeBinaryOne] using hi
  simp only [nativeBinaryOne, List.getElem_map, List.getElem_range, residueBoolWord,
    List.getElem_ofFn]
  change (i == 0) = nativeFieldBit ((residueOne (ZMod 2) e).get ⟨i,hlt⟩)
  have hg : (residueOne (ZMod 2) e).get ⟨i,hlt⟩ = if i = 0 then 1 else 0 :=
    Vector.getElem_ofFn hlt
  rw [hg]
  by_cases h : i = 0 <;> simp [h, beq_eq_decide, nativeFieldBit]

theorem nativeBinaryZero_eq_residueBoolWord (e : ℕ) :
    List.replicate e false = residueBoolWord (residueZero (ZMod 2) e) := by
  apply List.ext_getElem (by simp [residueBoolWord])
  intro i hi hi'
  simp [residueBoolWord, residueZero, Vector.get]

/-- Public unary layout size, modulus, and the coefficient word to invert. -/
abbrev NativeInverseInput := ℕ × (List Bool × List Bool)

def nativeInverseEncoding : NativeInverseInput ↪ List Bool :=
  encPair encUnary (encPair encBits encBits)

def nativeInverseTest (p : NativeInverseInput) (v : List Bool) : Bool :=
  nativeBinaryFieldMul (p.2.1,p.2.2,v) == nativeBinaryOne p.2.2.length

/-- `find?` stops on the first passing candidate, in literal counted order. -/
def nativeBinaryInverseFind (p : NativeInverseInput) : Option (List Bool) :=
  (nativeBoundedEnumeration (p.1,p.2.2.length)).find? (nativeInverseTest p)

theorem nativeBinaryInverseFind_polytime :
    ComputableInPolyTime nativeBinaryInverseFind nativeInverseEncoding (encOption encBits) := by
  have hseed : ComputableInPolyTime (fun p : NativeInverseInput => (p.1,p.2.2.length))
      nativeInverseEncoding nativeEnumerationEncoding := by
    unfold nativeInverseEncoding nativeEnumerationEncoding
    fun_prop
  apply ComputableInPolyTime.findWithInput (nativeBoundedEnumeration_polytime.comp hseed)
  have hmulIn : ComputableInPolyTime
      (fun p : NativeInverseInput × List Bool => (p.1.2.1,p.1.2.2,p.2))
      (encPair nativeInverseEncoding encBits) nativeMulEncoding := by
    unfold nativeInverseEncoding nativeMulEncoding
    fun_prop
  have he : ComputableInPolyTime (fun p : NativeInverseInput × List Bool => p.1.2.2.length)
      (encPair nativeInverseEncoding encBits) encUnary := by
    unfold nativeInverseEncoding
    fun_prop
  exact (nativeBinaryFieldMul_polytime.comp hmulIn).beq (nativeBinaryOne_polytime.comp he)

def nativeBinaryFieldInverse (p : NativeInverseInput) : List Bool :=
  (nativeBinaryInverseFind p).getD (List.replicate p.2.2.length false)

theorem nativeBinaryFieldInverse_polytime :
    ComputableInPolyTime nativeBinaryFieldInverse nativeInverseEncoding encBits := by
  apply nativeBinaryInverseFind_polytime.optionGetDWithInput
  apply (ComputableInPolyTime.bitsReplicate false).comp
  unfold nativeInverseEncoding
  fun_prop

/-- Candidate-by-candidate truth values and the first passing candidate
match exactly, before applying the zero fallback. -/
theorem nativeBinaryInverseFind_counted {h e : ℕ} (he : 2 ^ e ≤ nativeLayoutFieldBudget h)
    (m : Vector (ZMod 2) (e + 1)) (u : Vector (ZMod 2) e) :
    nativeBinaryInverseFind (h,residueBoolWord m,residueBoolWord u) =
      ((countedFind (fun v =>
        let r := chargedResidueMul m u v
        (decide (r.1 = residueOne (ZMod 2) e), r.2 + e)) (chargedBinaryTails e).1).1).map
          residueBoolWord := by
  have hw : (residueBoolWord u).length = e := by simp [residueBoolWord]
  unfold nativeBinaryInverseFind
  dsimp only
  rw [hw, nativeBoundedEnumeration_exact he, List.find?_map, countedFind_exact]
  congr 2
  funext v
  simp only [Function.comp_apply, nativeInverseTest]
  rw [hw, nativeBinaryOne_eq_residueBoolWord, nativeBinaryFieldMul_counted,
    beq_eq_decide]
  simp only [(residueBoolWord_injective e).eq_iff]

theorem nativeBinaryFieldInverse_counted {h e : ℕ} (he : 2 ^ e ≤ nativeLayoutFieldBudget h)
    (m : Vector (ZMod 2) (e + 1)) (u : Vector (ZMod 2) e) :
    nativeBinaryFieldInverse (h,residueBoolWord m,residueBoolWord u) =
      residueBoolWord (chargedResidueInv m u).1 := by
  have hw : (residueBoolWord u).length = e := by simp [residueBoolWord]
  simp only [nativeBinaryFieldInverse, nativeBinaryInverseFind_counted he, hw,
    nativeBinaryZero_eq_residueBoolWord, chargedResidueInv]
  generalize (countedFind (fun v =>
    let r := chargedResidueMul m u v
    (decide (r.1 = residueOne (ZMod 2) e), r.2 + e)) (chargedBinaryTails e).1).1 = result
  cases result <;> rfl

/-- Division runs the same counted inverse on the denominator, then the
same counted multiplication. All word arguments are ordinary flat packets. -/
def nativeBinaryFieldDiv (p : ℕ × NativeMulInput) : List Bool :=
  nativeBinaryFieldMul (p.2.1,p.2.2.1,nativeBinaryFieldInverse (p.1,p.2.1,p.2.2.2))

def nativeDivisionEncoding : (ℕ × NativeMulInput) ↪ List Bool :=
  encPair encUnary nativeMulEncoding

theorem nativeBinaryFieldDiv_polytime :
    ComputableInPolyTime nativeBinaryFieldDiv nativeDivisionEncoding encBits := by
  have hpre : ComputableInPolyTime
      (fun p : ℕ × NativeMulInput => (p.1,p.2.1,p.2.2.2))
      nativeDivisionEncoding nativeInverseEncoding := by
    unfold nativeDivisionEncoding nativeMulEncoding nativeInverseEncoding
    fun_prop
  have hm : ComputableInPolyTime (fun p : ℕ × NativeMulInput => p.2.1)
      nativeDivisionEncoding encBits := by
    unfold nativeDivisionEncoding nativeMulEncoding
    fun_prop
  have hu : ComputableInPolyTime (fun p : ℕ × NativeMulInput => p.2.2.1)
      nativeDivisionEncoding encBits := by
    unfold nativeDivisionEncoding nativeMulEncoding
    fun_prop
  exact nativeBinaryFieldMul_polytime.comp
    (hm.prod (hu.prod (nativeBinaryFieldInverse_polytime.comp hpre)))

theorem nativeBinaryFieldDiv_counted {h e : ℕ} (he : 2 ^ e ≤ nativeLayoutFieldBudget h)
    (m : Vector (ZMod 2) (e + 1)) (u v : Vector (ZMod 2) e) :
    nativeBinaryFieldDiv (h,residueBoolWord m,residueBoolWord u,residueBoolWord v) =
      residueBoolWord (chargedResidueDiv m u v).1 := by
  unfold nativeBinaryFieldDiv
  dsimp only
  rw [nativeBinaryFieldInverse_counted he, nativeBinaryFieldMul_counted]
  rfl

end Papers.LowTotalDegree.Tuple
