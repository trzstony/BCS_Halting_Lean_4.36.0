import NativeWordArrays
import NativeDetectorWords

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-! Explicit seed occurrences of the coefficient detector. The outer array
is framed, every row is a raw binary coefficient vector, and collisions
remain separate occurrences with the same denominator. -/

namespace HaltingLCS.NativeCoefficientRows

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeWordArrays
open Papers.LowTotalDegree.Tuple

abbrev Seed := List (List Bool)
abbrev Row := List Bool
def encSeed : Seed ↪ List Bool := encList encBits

def modulus (d : ℕ) : List Bool := (fieldSetup (2 * d)).2.1.getD []

theorem modulus_polytime :
    ComputableInPolyTime modulus encUnary encBits := by
  exact optionGetDWithInput
    (fieldSetup_polytime.comp (unary_mul' (const 2) id')).snd'.fst' (const [])

def row (d : ℕ) (z : Seed) : Row :=
  detectorWord (d, modulus d, z.getD 0 [], z.getD 1 [])

theorem row_polytime :
    ComputableInPolyTime (fun p : ℕ × Seed => row p.1 p.2)
      (encPair encUnary encSeed) encBits := by
  have hd := fst encUnary encSeed
  have hz := snd encUnary encSeed
  exact detectorWord_polytime.comp (hd.prod ((modulus_polytime.comp hd).prod
    ((listGetDWithInput hz (const 0) []).prod (listGetDWithInput hz (const 1) []))))

def rows (d : ℕ) : List Row := (detectorPairs d).map (row d)

theorem rows_polytime :
    ComputableInPolyTime rows encUnary (encList encBits) :=
  mapWithInput detectorPairs_polytime row_polytime

def rowArray (d : ℕ) : Array Row := (rows d).toArray

theorem rowArray_polytime :
    ComputableInPolyTime rowArray encUnary (arrayEnc encBits) :=
  (toArray_polytime encBits).comp rows_polytime

theorem row_length (d : ℕ) (z : Seed) : (row d z).length = d := by
  simp [row, detectorWord]

theorem rowArray_width (d : ℕ) (r : Row) (h : r ∈ (rowArray d).toList) : r.length = d := by
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp h
  exact row_length d z

theorem rows_zero : rows 0 = [[]] := by
  simp [rows, detectorPairs, row, detectorWord]

theorem rows_length_positive {d : ℕ} (hd : 0 < d) :
    (rows d).length = fieldOrder (2 * d) ^ 2 := by
  simp [rows, detectorPairs_positive_length hd]

theorem row_with_modulus {d : ℕ}
    (m : Vector (ZMod 2) (fieldWidth (2 * d) + 1))
    (hm : (fieldSetup (2 * d)).2.1 = some (residueBoolWord m))
    (t : Vector (ZMod 2) (fieldWidth (2 * d))) (dual : List Bool) :
    row d [residueBoolWord t, dual] =
      (List.range d).map (fun j =>
        Cslib.BitString.listDot (residueBoolWord (residuePower m t j)) dual) := by
  have h : modulus d = residueBoolWord m := by simp [modulus, hm]
  change detectorWord (d, modulus d, residueBoolWord t, dual) = _
  rw [h, detectorWord_exact]

def firstRows (n : ℕ) : Array Row := rowArray ((words 8 n).length)

theorem firstRows_polytime :
    ComputableInPolyTime firstRows encUnary (arrayEnc encBits) :=
  rowArray_polytime.comp ((length_list encWord).comp (words_polytime 8))

abbrev WeightedRow := Row × ℕ × ℕ

def encWeightedRow : WeightedRow ↪ List Bool := encPair encBits (encPair encNat encNat)

def weightedRows (d : ℕ) : Array WeightedRow :=
  ((rows d).map fun r => (r, 1, (rows d).length)).toArray

theorem weightedRows_polytime :
    ComputableInPolyTime weightedRows encUnary (arrayEnc encWeightedRow) := by
  have hn := unary_to_binary.comp ((length_list encBits).comp rows_polytime)
  have h : ComputableInPolyTime (fun p : ℕ × Row => (p.2, 1, (rows p.1).length))
      (encPair encUnary encBits) encWeightedRow :=
    (snd encUnary encBits).prod ((const 1).prod (hn.comp (fst encUnary encBits)))
  exact (toArray_polytime encWeightedRow).comp (mapWithInput rows_polytime h)

theorem weightedRows_exact (d : ℕ) :
    (weightedRows d).toList = (rows d).map fun r => (r, 1, (rows d).length) := rfl

end HaltingLCS.NativeCoefficientRows

#print axioms HaltingLCS.NativeCoefficientRows.rowArray_polytime
#print axioms HaltingLCS.NativeCoefficientRows.firstRows_polytime
#print axioms HaltingLCS.NativeCoefficientRows.weightedRows_polytime
#print axioms HaltingLCS.NativeCoefficientRows.row_with_modulus
