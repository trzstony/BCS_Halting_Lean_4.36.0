import NativeBinarySelection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot

/-! Native nullspace basis program for binary legal-view systems.
The saved elimination pivots are triangular in insertion order. A
reverse pass computes the dependent coordinates of each free basis bit. -/
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace HaltingLCS.NativeBinaryNullspace

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeBinarySelection HaltingLCS.NativeCoefficientRows
open Cslib.BitString (listDot listSingle listSingles)

def solvePivot (r : Row) (p : Pivot) : Row :=
  if listDot p.2 r then r.zipWith Bool.xor (listSingle r.length p.1) else r

theorem solvePivot_polytime :
    ComputableInPolyTime (fun x : Row × Pivot => solvePivot x.1 x.2)
      (encPair encBits ep) encBits := by
  have hr := fst encBits ep
  have hp := snd encBits ep
  have hd := bitsListDot hp.snd' hr
  have hc := bitsSingle.comp ((length_bits_comp hr).prod hp.fst')
  exact hd.ite (bitsZipWithInput Bool.xor hr hc) hr

theorem solvePivot_length (r : Row) (p : Pivot) : (solvePivot r p).length = r.length := by
  unfold solvePivot
  split
  · simp [listSingle, List.length_zipWith]
  · rfl

def solve (ps : Pivots) (r : Row) : Row := ps.reverse.foldl solvePivot r

theorem solve_cons (p : Pivot) (ps : Pivots) (r : Row) :
    solve (p :: ps) r = solvePivot (solve ps r) p := by
  simp [solve, List.reverse_cons, List.foldl_append]

private theorem fold_length (ps : Pivots) (r : Row) :
    (ps.foldl solvePivot r).length = r.length := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih => exact (ih (solvePivot r p)).trans (solvePivot_length r p)

theorem solve_length (ps : Pivots) (r : Row) : (solve ps r).length = r.length :=
  fold_length ps.reverse r

theorem solve_polytime :
    ComputableInPolyTime (fun x : Pivots × Row => solve x.1 x.2)
      (encPair eP encBits) encBits := by
  let hps := fst eP encBits
  let hr := snd eP encBits
  refine foldlWith (encA := ep) (encL := eP) (encB := encBits) (encP := encBool)
    (par := fun _ => true) (list := fun x => x.1.reverse) (step := fun _ r p => solvePivot r p)
    (const true) ((listReverse ep).comp hps) hr
    (solvePivot_polytime.comp ((fst (encPair encBool encBits) ep).snd'.prod
      (snd (encPair encBool encBits) ep))) (length_bits_comp hr).polyBounded ?_
  exact fun p i _ => (fold_length (p.1.reverse.take i) p.2).le

def freeIndices (n : ℕ) (ps : Pivots) : List ℕ :=
  (List.range n).filter fun j => !(ps.any fun p => p.1 == j)

theorem mem_freeIndices (n : ℕ) (ps : Pivots) (j : ℕ) :
    j ∈ freeIndices n ps ↔ j < n ∧ ∀ p ∈ ps, p.1 ≠ j := by
  simp [freeIndices]

theorem freeIndices_polytime :
    ComputableInPolyTime (fun x : ℕ × Pivots => freeIndices x.1 x.2)
      (encPair encUnary eP) (encList encUnary) := by
  let e := encPair encUnary eP
  have hs : ComputableInPolyTime (fun x : ℕ × Pivots => List.range x.1)
      e (encList encUnary) := range.comp (fst encUnary eP)
  let et := encPair e encUnary
  have hp := (fst e encUnary).snd'
  have hj := snd e encUnary
  have p := snd et ep
  have ht := fst et ep
  have hc : ComputableInPolyTime (fun z : (ℕ × Pivots) × ℕ =>
      z.1.2.any fun p => p.1 == z.2) et encBool :=
    anyWithInput hp (p.fst'.beq (hj.comp ht))
  exact filterWithInput hs (bool_not.comp hc)

def kernelRowsFrom (n : ℕ) (ps : Pivots) : List Row :=
  (freeIndices n ps).map fun j => solve ps (listSingle n j)

theorem kernelRowsFrom_polytime :
    ComputableInPolyTime (fun x : ℕ × Pivots => kernelRowsFrom x.1 x.2)
      (encPair encUnary eP) eRows := by
  let e := encPair encUnary eP
  have h := fst e encUnary
  have hj := snd e encUnary
  have hs := bitsSingle.comp (h.fst'.prod hj)
  exact mapWithInput freeIndices_polytime (solve_polytime.comp (h.snd'.prod hs))

def kernelRows (x : Input) : List Row :=
  kernelRowsFrom x.1 (scan x.1 x.2).1

theorem kernelRows_polytime : ComputableInPolyTime kernelRows eInput eRows :=
  kernelRowsFrom_polytime.comp ((fst encUnary eRows).prod scan_polytime.fst')

theorem kernelRowsFrom_length (n : ℕ) (ps : Pivots) (v : Row)
    (hv : v ∈ kernelRowsFrom n ps) : v.length = n := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  rw [solve_length]
  simp [listSingle]

/-- Project every standard-coordinate row, then keep an independent original
sublist. This is useful when a consumer only needs some legal answer basis. -/
def projectedRows (x : Input) : List Row :=
  let ps := (scan x.1 x.2).1
  (listSingles x.1).map (solve ps)

theorem projectedRows_polytime : ComputableInPolyTime projectedRows eInput eRows := by
  have hp := scan_polytime.fst'
  have hs := bitsSingles.comp (fst encUnary eRows)
  exact mapWithInput hs (solve_polytime.comp ((hp.comp (fst eInput encBits)).prod (snd eInput encBits)))

def basisProgram (x : Input) : List Row :=
  (scan x.1 (projectedRows x)).2

theorem basisProgram_polytime : ComputableInPolyTime basisProgram eInput eRows :=
  scan_polytime.snd'.comp ((fst encUnary eRows).prod projectedRows_polytime)

end HaltingLCS.NativeBinaryNullspace
