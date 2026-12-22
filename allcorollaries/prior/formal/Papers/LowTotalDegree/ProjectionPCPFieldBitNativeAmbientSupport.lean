module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAmbient
import Mathlib.Tactic

/-! Exact ambient point support, including deduplication and the inverse
to slicing, for the literal tuple of field-digit packets. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAmbientSupport

open Papers.LowTotalDegree.Tuple ProjectionPCPFieldBitChosenField
open ProjectionPCPFieldBitNativeChunks ProjectionPCPFieldBitNativeAmbient

private theorem chunks_succ (k d : ℕ) (w : List Bool) :
    chunks ((k, d + 1), w) = w.take k :: chunks ((k, d), w.drop k) := by
  unfold chunks
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [chunk, mul_zero, List.drop_zero]
  apply congrArg (List.cons (w.take k))
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, Nat.mul_succ, List.drop_drop]
  rw [Nat.add_comm (k * j) k]

theorem flatten_chunks (k d : ℕ) (w : List Bool) (hlen : w.length = k * d) :
    (chunks ((k, d), w)).flatten = w := by
  induction d generalizing w with
  | zero =>
    have he : w = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst w
    rfl
  | succ d ih =>
    rw [chunks_succ, List.flatten_cons, ih, List.take_append_drop]
    rw [List.length_drop, hlen, Nat.mul_succ, Nat.add_sub_cancel]

theorem flatten_len {k d : ℕ} (a : Fin d → List Bool) (h : ∀ i, (a i).length = k) :
    (List.ofFn a).flatten.length = k * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, h, ih _ (fun i => h i.succ),
      Nat.mul_succ, Nat.add_comm]

theorem typed_word {k : ℕ} (w : List Bool) (h : w.length = k) :
    ∃ v : Vector (ZMod 2) k, residueBoolWord v = w := by
  let v : Vector (ZMod 2) k := Vector.ofFn
    (fun i => if w[i.val]'(h ▸ i.isLt) then 1 else 0)
  refine ⟨v, List.ext_getElem (by simp [residueBoolWord, h]) ?_⟩
  intro j hj hj'
  simp only [residueBoolWord, List.getElem_ofFn]
  have hV : v.get ⟨j, h ▸ hj'⟩ = if w[j] then 1 else 0 :=
    Vector.getElem_ofFn _
  rw [hV]
  cases w[j] <;> decide

theorem ambient_mem (p : ℕ × Bool) (hp : 2 < p.1)
    (a : Fin (ambientDim p) → List Bool) (ha : ∀ i, (a i).length = fieldBits p.1) :
    List.ofFn a ∈ ambientPoints p := by
  obtain ⟨v, hv⟩ := typed_word (List.ofFn a).flatten (flatten_len a ha)
  unfold ambientPoints
  rw [rawAmbient_exact p hp]
  apply List.mem_map.mpr
  refine ⟨(List.ofFn a).flatten, ?_, chunks_flatten_ofFn a ha⟩
  exact List.mem_map.mpr ⟨v, binaryTailVectors_complete _ v, hv⟩

theorem ambient_nodup (p : ℕ × Bool) (hp : 2 < p.1) : (ambientPoints p).Nodup := by
  have hn : (rawAmbient p).Nodup := by
    unfold rawAmbient nativeBoundedEnumeration
    rw [Cslib.BitString.enumList_eq_ofFn]
    exact List.nodup_ofFn.mpr (List.ofFn_injective.comp (Cslib.BitString.equivFin _).symm.injective)
  unfold ambientPoints
  apply hn.map_on
  intro a ha b hb he
  rw [rawAmbient_exact p hp] at ha hb
  have hA : a.length = ambientWidth p := by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
    simp [residueBoolWord]
  have hB : b.length = ambientWidth p := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
    simp [residueBoolWord]
  exact (flatten_chunks _ _ a hA).symm.trans
    ((congrArg List.flatten he).trans (flatten_chunks _ _ b hB))

theorem chunk_length_of_lt {k d j : ℕ} {w : List Bool}
    (hw : w.length = k * d) (hj : j < d) :
    (chunk (((k, d), w), j)).length = k := by
  have hle : k * (j + 1) ≤ k * d := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at hle
  simp only [chunk, List.length_take, List.length_drop, hw]
  exact min_eq_left (by omega)

theorem ambient_repr (p : ℕ × Bool) (hp : 2 < p.1) {z : List (List Bool)}
    (hz : z ∈ ambientPoints p) :
    ∃ a : Fin (ambientDim p) → Vector (ZMod 2) (fieldBits p.1),
      z = List.ofFn (fun i => residueBoolWord (a i)) := by
  unfold ambientPoints at hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  rw [rawAmbient_exact p hp] at hw
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hw
  have hlen : (residueBoolWord w).length = fieldBits p.1 * ambientDim p := by
    simp [residueBoolWord, ambientWidth]
  have hc (i : Fin (ambientDim p)) :
      ∃ a : Vector (ZMod 2) (fieldBits p.1),
        residueBoolWord a =
          chunk (((fieldBits p.1, ambientDim p), residueBoolWord w), i.val) :=
    typed_word _ (chunk_length_of_lt hlen i.isLt)
  classical
  refine ⟨fun i => (hc i).choose, ?_⟩
  apply List.ext_getElem (by simp [chunks])
  intro j hj hj'
  simp only [chunks, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact ((hc ⟨j, by simpa using hj'⟩).choose_spec).symm

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAmbientSupport
