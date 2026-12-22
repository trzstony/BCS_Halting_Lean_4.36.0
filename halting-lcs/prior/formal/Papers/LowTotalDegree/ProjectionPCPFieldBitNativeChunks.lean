module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativePointCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic

/-! Fixed-width affine coordinate packets, decoded by slicing, rather
than enumerating or storing a field operation table. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeChunks

open Turing.MultiTapeTM ProjectionPCPFieldBitNativePointCode

abbrev Input := (ℕ × ℕ) × List Bool

def inputEncoding : Input ↪ List Bool :=
  encPair (encPair encUnary encUnary) encBits

def chunk (p : Input × ℕ) : List Bool :=
  (p.1.2.drop (p.1.1.1 * p.2)).take p.1.1.1

theorem chunk_polytime :
    ComputableInPolyTime chunk (encPair inputEncoding encUnary) encBits := by
  apply ComputableInPolyTime.bitsTakeWithInput
  · apply ComputableInPolyTime.bitsDropWithInput
    · unfold inputEncoding
      fun_prop
    · apply ComputableInPolyTime.unary_mul'
      · unfold inputEncoding
        fun_prop
      · unfold inputEncoding
        fun_prop
  · unfold inputEncoding
    fun_prop

def chunks (p : Input) : PointWords :=
  (List.range p.1.2).map (fun j => chunk (p, j))

theorem chunks_polytime :
    ComputableInPolyTime chunks inputEncoding pointWordsEncoding := by
  unfold chunks pointWordsEncoding
  apply ComputableInPolyTime.mapWithInput _ chunk_polytime
  unfold inputEncoding
  fun_prop

theorem chunk_flatten_ofFn {k d : ℕ} (x : Fin d → List Bool)
    (hx : ∀ i, (x i).length = k) (j : Fin d) :
    chunk (((k, d), (List.ofFn x).flatten), j.val) = x j := by
  induction d with
  | zero => exact j.elim0
  | succ d ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    cases j using Fin.cases with
    | zero =>
      simp only [chunk, Fin.val_zero, mul_zero, List.drop_zero]
      rw [List.take_append, hx, Nat.sub_self, List.take_zero, List.append_nil,
        List.take_of_length_le (by rw [hx])]
    | succ j =>
      have hd : k * j.succ.val = (x 0).length + k * j.val := by
        simp only [Fin.val_succ, mul_add, mul_one, hx]
        exact Nat.add_comm _ _
      unfold chunk
      dsimp only
      rw [hd, List.drop_append, Nat.add_sub_cancel_left]
      have hlen : (x 0).length ≤ (x 0).length + k * j.val := Nat.le_add_right _ _
      rw [List.drop_of_length_le hlen, List.nil_append]
      exact ih (fun i => x i.succ) (fun i => hx i.succ) j

theorem chunks_flatten_ofFn {k d : ℕ} (x : Fin d → List Bool)
    (hx : ∀ i, (x i).length = k) :
    chunks ((k, d), (List.ofFn x).flatten) = List.ofFn x := by
  apply List.ext_getElem (by simp [chunks])
  intro j hj hj'
  simp only [chunks, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact chunk_flatten_ofFn x hx ⟨j, by simpa using hj'⟩

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeChunks
