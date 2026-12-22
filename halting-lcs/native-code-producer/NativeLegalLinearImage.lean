import NativeBinaryNullspaceBasis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot

/-! Native basis for the image of the solutions of a binary linear system.
For a constructed punctured view, the equations impose the sampled partial
constraints on coefficient coordinates, and the readout lists the actual
Hadamard and repeated-input slots. Duplicate slots are permitted. -/
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 200000

namespace HaltingLCS.NativeLegalLinearImage

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeBinarySelection HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeBinaryNullspace
open Submodule

def pull (x : List Row × Row) : Row :=
  x.1.map fun r => Cslib.BitString.listDot r x.2

theorem pull_polytime :
    ComputableInPolyTime pull (encPair eRows encBits) encBits := by
  let e := encPair eRows encBits
  have h := fst eRows encBits
  have hr := (snd eRows encBits).comp (fst e encBits)
  have hx := bitsListDot (snd e encBits) hr
  exact mapToBitsWithInput h hx

abbrev Input := ℕ × (List Row × List Row)
def encInput : Input ↪ List Bool := encPair encUnary (encPair eRows eRows)

def mappedRows (x : Input) : List Row :=
  (basisProgram (x.1,x.2.1)).map fun r => pull (x.2.2,r)

def imageBasis (x : Input) : List Row :=
  (scan x.2.2.length (mappedRows x)).2

attribute [local irreducible] basisProgram pull

theorem mappedRows_polytime : ComputableInPolyTime mappedRows encInput eRows := by
  have hn := fst encUnary (encPair eRows eRows)
  have hq := snd encUnary (encPair eRows eRows)
  have hb := basisProgram_polytime.comp (hn.prod hq.fst')
  have hc := hq.snd'.comp (fst encInput encBits)
  have hr := snd encInput encBits
  have hx : ComputableInPolyTime (fun x : Input × Row => pull (x.1.2.2,x.2))
      (encPair encInput encBits) encBits := by
    simpa only [Function.comp_def] using pull_polytime.comp (hc.prod hr)
  exact mapWithInput hb hx

theorem imageBasis_polytime : ComputableInPolyTime imageBasis encInput eRows := by
  have hc := (snd encUnary (encPair eRows eRows)).snd'
  exact scan_polytime.snd'.comp (((length_list encBits).comp hc).prod mappedRows_polytime)

def readout (n : ℕ) (cols : List Row) : V n →ₗ[F₂] V cols.length :=
  LinearMap.pi fun j => rowFunctional n (rowVec n (cols.get j))

attribute [local semireducible] pull

theorem readout_wire {n : ℕ} {cols : List Row} {v : Row}
    (hc : ∀ r ∈ cols, r.length = n) (hv : v.length = n) :
    rowVec cols.length (pull (cols,v)) = readout n cols (rowVec n v) := by
  funext j
  have he : (pull (cols,v)).length = cols.length := by simp [pull]
  rw [rowVec_getElem he j]
  change bitValue ((cols.map (fun col => Cslib.BitString.listDot col v))[j.val]'(by simpa using j.isLt)) = _
  rw [List.getElem_map]
  exact rowDot (hc (cols.get j) (List.get_mem ..)) hv

theorem mappedRows_width (x : Input) (r : Row) (hr : r ∈ mappedRows x) :
    r.length = x.2.2.length := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
  simp [pull]

attribute [local semireducible] basisProgram

theorem mappedRows_span (n : ℕ) (mat cols : List Row)
    (hm : ∀ r ∈ mat, r.length = n) (hc : ∀ r ∈ cols, r.length = n) :
    rowSpace cols.length (mappedRows (n,mat,cols)) = (equations n mat).map (readout n cols) := by
  let B := basisProgram (n,mat)
  have hwidth (r : Row) (hr : r ∈ B) : r.length = n :=
    (scan_bounded n (projectedRows (n,mat))).2.2.2 r hr
  have hh : rowSet cols.length (mappedRows (n,mat,cols)) = (readout n cols) '' rowSet n B := by
    ext u
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
      exact ⟨rowVec n v, ⟨v,hv,rfl⟩, (readout_wire hc (hwidth v hv)).symm⟩
    · rintro ⟨v,⟨r,hr,rfl⟩,rfl⟩
      exact ⟨pull (cols,r), List.mem_map.mpr ⟨r,hr,rfl⟩, readout_wire hc (hwidth r hr)⟩
  rw [rowSpace, hh, ← Submodule.map_span, ← rowSpace, basisProgram_span n mat hm]

theorem imageBasis_span (n : ℕ) (mat cols : List Row)
    (hm : ∀ r ∈ mat, r.length = n) (hc : ∀ r ∈ cols, r.length = n) :
    rowSpace cols.length (imageBasis (n,mat,cols)) = (equations n mat).map (readout n cols) :=
  (scan_correct (mappedRows (n,mat,cols)) (mappedRows_width (n,mat,cols))).retained_span.trans
    (mappedRows_span n mat cols hm hc)

theorem imageBasis_independent (x : Input) :
    LinearIndependent F₂ (rowFamily x.2.2.length (imageBasis x)) :=
  (scan_correct (mappedRows x) (mappedRows_width x)).independent

end HaltingLCS.NativeLegalLinearImage

#print axioms HaltingLCS.NativeLegalLinearImage.imageBasis_polytime
#print axioms HaltingLCS.NativeLegalLinearImage.imageBasis_span
#print axioms HaltingLCS.NativeLegalLinearImage.imageBasis_independent
