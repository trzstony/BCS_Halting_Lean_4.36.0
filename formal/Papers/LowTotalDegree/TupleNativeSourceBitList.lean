module

public import Papers.LowTotalDegree.TupleNativeSourceTreeWire
import Mathlib.Tactic

/-! Native input coding for the source's nested tree representation of
bit lists. Booleans are the leaf and the pair of leaves respectively.
No exponential or numeric Gödel coding is used. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

/-- One list cell: a branch tag, the encoded bit, then the remaining list. -/
def nativeSourceBitCell (b : Bool) : List Bool :=
  if b then [true, true, false, false] else [true, false]

/-- A list of source bits, in exactly its preorder wire representation. -/
def nativeSourceBitList (bits : List Bool) : List Bool :=
  bits.flatMap nativeSourceBitCell ++ [false]

theorem nativeSourceBitList_polytime :
    ComputableInPolyTime nativeSourceBitList encBits encBits := by
  have hc : ComputableInPolyTime (fun p : List Bool × Bool => nativeSourceBitCell p.2)
      (encPair encBits encBool) encBits := by
    unfold nativeSourceBitCell
    exact (ComputableInPolyTime.snd encBits encBool).ite
      (ComputableInPolyTime.const [true, true, false, false])
      (ComputableInPolyTime.const [true, false])
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.flatMapToBitsWithInput
      (f := fun _ => nativeSourceBitCell) ComputableInPolyTime.bitsToList hc)
    (ComputableInPolyTime.const [false])

@[simp] theorem nativeSourceBitList_nil : nativeSourceBitList [] = [false] := rfl

@[simp] theorem nativeSourceBitList_cons (b : Bool) (l : List Bool) :
    nativeSourceBitList (b :: l) = nativeSourceBitCell b ++ nativeSourceBitList l := by
  simp only [nativeSourceBitList, List.flatMap_cons, List.append_assoc]

theorem nativeSourceBitList_length_le (l : List Bool) :
    (nativeSourceBitList l).length ≤ 4 * l.length + 1 := by
  induction l with
  | nil => decide
  | cons b l ih =>
      have hb : (nativeSourceBitCell b).length ≤ 4 := by cases b <;> decide
      simp only [nativeSourceBitList_cons, List.length_append, List.length_cons]
      omega

end Papers.LowTotalDegree.Tuple
