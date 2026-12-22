module

public import Papers.LowTotalDegree.TupleNativeSourceBitList
import Mathlib.Tactic

/-! The describer's serialized input is one tree containing the fixed
parameters and two variable original-question words. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

abbrev NativeSourceDescInput := List Bool × (List Bool × List Bool)

def nativeSourceDescInputEncoding : NativeSourceDescInput ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

def nativeSourceDescInput (p : NativeSourceDescInput) : List Bool :=
  [true] ++ p.1 ++ [true] ++ nativeSourceBitList p.2.1 ++ nativeSourceBitList p.2.2

theorem nativeSourceDescInput_polytime :
    ComputableInPolyTime nativeSourceDescInput nativeSourceDescInputEncoding encBits := by
  have hparam : ComputableInPolyTime (fun p : NativeSourceDescInput => p.1)
      nativeSourceDescInputEncoding encBits := by unfold nativeSourceDescInputEncoding; fun_prop
  have hl : ComputableInPolyTime (fun p : NativeSourceDescInput => p.2.1)
      nativeSourceDescInputEncoding encBits := by unfold nativeSourceDescInputEncoding; fun_prop
  have hr : ComputableInPolyTime (fun p : NativeSourceDescInput => p.2.2)
      nativeSourceDescInputEncoding encBits := by unfold nativeSourceDescInputEncoding; fun_prop
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hparam)
        (ComputableInPolyTime.const [true])) (nativeSourceBitList_polytime.comp hl))
    (nativeSourceBitList_polytime.comp hr)

theorem nativeSourceDescInput_length_le (p : NativeSourceDescInput) :
    (nativeSourceDescInput p).length ≤ p.1.length + 4 * p.2.1.length + 4 * p.2.2.length + 4 := by
  have hl := nativeSourceBitList_length_le p.2.1
  have hr := nativeSourceBitList_length_le p.2.2
  simp only [nativeSourceDescInput, List.length_append, List.length_singleton]
  omega

end Papers.LowTotalDegree.Tuple
