module

public import Papers.LowTotalDegree.TupleNativeSourceBitList
import Mathlib.Tactic

/-! A streaming reader for source bit-list trees. A final success bit makes
malformed words (including trailing bytes after the leaf) distinguishable
from exactly encoded lists without charging an unbounded integer conversion. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

inductive NativeSourceBitReadState
  | cell | bit | leftLeaf | rightLeaf | finished | bad
  deriving DecidableEq

private def nativeSourceBitReadStateCode : NativeSourceBitReadState → Fin 6
  | .cell => 0
  | .bit => 1
  | .leftLeaf => 2
  | .rightLeaf => 3
  | .finished => 4
  | .bad => 5

instance : Finite NativeSourceBitReadState :=
  Finite.of_injective nativeSourceBitReadStateCode (by
    intro a b h
    cases a <;> cases b <;> first | rfl | contradiction)

def nativeSourceBitReadTransducer : Transducer Bool NativeSourceBitReadState where
  q₀ := .cell
  step
    | .cell, false => (.finished, [])
    | .cell, true => (.bit, [])
    | .bit, false => (.cell, [false])
    | .bit, true => (.leftLeaf, [])
    | .leftLeaf, false => (.rightLeaf, [])
    | .rightLeaf, false => (.cell, [true])
    | _, _ => (.bad, [])
  final q := [decide (q = .finished)]
  length_step_le q b := by cases q <;> cases b <;> decide
  length_final_le _ := by simp only [List.length_singleton]; decide

def nativeSourceBitReadWord (w : List Bool) : List Bool :=
  nativeSourceBitReadTransducer.run .cell w

theorem nativeSourceBitReadWord_polytime :
    ComputableInPolyTime nativeSourceBitReadWord encBits encBits :=
  (ComputableInDegree.of_transducer
    (encIn := encBits) (encMid := encBits) (f := nativeSourceBitReadWord)
    nativeSourceBitReadTransducer (fun _ => rfl)).computableInPolyTime

theorem nativeSourceBitReadWord_exact (bits : List Bool) :
    nativeSourceBitReadWord (nativeSourceBitList bits) = bits ++ [true] := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
      rw [nativeSourceBitList_cons]
      cases b
      · change false :: nativeSourceBitReadWord (nativeSourceBitList bits) = _
        rw [ih]
        rfl
      · change true :: nativeSourceBitReadWord (nativeSourceBitList bits) = _
        rw [ih]
        rfl

def nativeSourceBitReadResult (w : List Bool) : Option (List Bool) :=
  if w.getD (w.length - 1) false then some (w.take (w.length - 1)) else none

theorem nativeSourceBitReadResult_polytime :
    ComputableInPolyTime nativeSourceBitReadResult encBits (encOption encBits) := by
  have hw := ComputableInPolyTime.id' (encIn := encBits)
  have hi : ComputableInPolyTime (fun w : List Bool => w.length - 1) encBits encUnary := by
    fun_prop
  have hb := ComputableInPolyTime.bitsGetDWithInput hw hi false
  have ht := ComputableInPolyTime.bitsTakeWithInput hw hi
  exact hb.ite ((ComputableInPolyTime.optionSome encBits).comp ht) (ComputableInPolyTime.const none)

def nativeSourceBitRead (w : List Bool) : Option (List Bool) :=
  nativeSourceBitReadResult (nativeSourceBitReadWord w)

theorem nativeSourceBitRead_polytime :
    ComputableInPolyTime nativeSourceBitRead encBits (encOption encBits) :=
  nativeSourceBitReadResult_polytime.comp nativeSourceBitReadWord_polytime

theorem nativeSourceBitRead_exact (bits : List Bool) :
    nativeSourceBitRead (nativeSourceBitList bits) = some bits := by
  rw [nativeSourceBitRead, nativeSourceBitReadWord_exact]
  have he : (bits ++ [true]).length - 1 = bits.length := by
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have hb : (bits ++ [true]).getD bits.length false = true := by simp
  simp only [nativeSourceBitReadResult, he, hb, ite_true, List.take_append_length]

end Papers.LowTotalDegree.Tuple
