import NativeDetectorFidelity
import Papers.LowTotalDegree.BCSHalting.CVYBaseLabels

set_option maxHeartbeats 430000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency true

/-! Native pullback of a Fourier mask by an explicitly serialized binary
linear comparison map. Columns are written in the output-mask width. -/
namespace HaltingLCS.NativeCodePulledMasks

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting Papers.LowTotalDegree.Tuple
open HaltingLCS.NativeDetectorFidelity
open CVYBase (Bits pulledMask functionalMask maskFunctional)
open Matrix
open scoped BigOperators

abbrev Input := List (List Bool) × List Bool
def encInput : Input ↪ List Bool := encPair (encList encBits) encBits

def pull (p : Input) : List Bool :=
  p.1.map (fun col => Cslib.BitString.listDot col p.2)

theorem pull_polytime : ComputableInPolyTime pull encInput encBits := by
  have hl := fst (encList encBits) encBits
  have hm := snd (encList encBits) encBits
  have hx : ComputableInPolyTime
      (fun x : Input × List Bool => Cslib.BitString.listDot x.2 x.1.2)
      (encPair encInput encBits) encBool :=
    bitsListDot (snd encInput encBits) (hm.comp (fst encInput encBits))
  exact mapToBitsWithInput hl hx

private theorem foldXorValue (l : List Bool) (b : Bool) :
    bitZ (l.foldl Bool.xor b) = bitZ b + (l.map bitZ).sum := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, bitZ_xor, List.map_cons, List.sum_cons, add_assoc]

private theorem dot_wire {n : ℕ} (x y : Bits (Fin n)) :
    Cslib.BitString.listDot (maskWire x) (maskWire y) = nativeFieldBit (x ⬝ᵥ y) := by
  have he : bitZ (Cslib.BitString.listDot (maskWire x) (maskWire y)) = x ⬝ᵥ y := by
    rw [Cslib.BitString.listDot, foldXorValue, show bitZ false = 0 by rfl, zero_add]
    unfold dotProduct
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [maskWire, List.length_zipWith]
    · intro i hi hj
      simp only [maskWire, List.getElem_map, List.getElem_zipWith, List.getElem_ofFn,
        bitZ_and, bitZ_nativeFieldBit, Fin.cast_mk]
  rw [← nativeFieldBit_bitZ (Cslib.BitString.listDot (maskWire x) (maskWire y)), he]

def columns {i j : ℕ} (L : Bits (Fin i) →ₗ[ZMod 2] Bits (Fin j)) : List (List Bool) :=
  List.ofFn (fun a => maskWire (L (Pi.single a 1)))

theorem pull_exact {i j : ℕ} (L : Bits (Fin i) →ₗ[ZMod 2] Bits (Fin j)) (w : Bits (Fin j)) :
    pull (columns L,maskWire w) = maskWire (pulledMask L w) := by
  simp only [pull, columns, List.map_ofFn, Function.comp_def, dot_wire]
  rfl

end HaltingLCS.NativeCodePulledMasks

#print axioms HaltingLCS.NativeCodePulledMasks.pull_polytime
#print axioms HaltingLCS.NativeCodePulledMasks.pull_exact
