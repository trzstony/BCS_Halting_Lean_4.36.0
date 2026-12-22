module

public import Papers.LowTotalDegree.ProjectionPCPNativeTableUnpack
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-! Compress the visible row labels to binary first-occurrence indices.
The Alice and Bob columns are indexed independently. No row is dropped,
and the projection column, numerator, and common denominator are unchanged. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPNativeRelabel

open Turing.MultiTapeTM ProjectionPCPNativeTableUnpack

abbrev Word := List Bool
abbrev Rows := List TypedRow
abbrev IndexedRow := ℕ × ℕ × (Fin 4 → Bool) × ℕ

noncomputable def rowsEncoding : Rows ↪ List Bool := encList typedRowEncoding
noncomputable def rowInputEncoding : (Rows × TypedRow) ↪ List Bool :=
  encPair rowsEncoding typedRowEncoding
noncomputable def indexedRowEncoding : IndexedRow ↪ List Bool :=
  encPair encNat (encPair encNat (encPair (encPi encBool) encNat))
noncomputable def indexedRowsEncoding : List IndexedRow ↪ List Bool :=
  encList indexedRowEncoding

def aliceColumn (rows : Rows) : List Word := rows.map Prod.fst
def bobColumn (rows : Rows) : List Word := rows.map (fun r => r.2.1)

def aliceIndex (rows : Rows) (x : Word) : ℕ := (aliceColumn rows).idxOf x
def bobIndex (rows : Rows) (y : Word) : ℕ := (bobColumn rows).idxOf y

def row (rows : Rows) (r : TypedRow) : IndexedRow :=
  (aliceIndex rows r.1, bobIndex rows r.2.1, r.2.2.1, r.2.2.2)

def relabel (rows : Rows) : List IndexedRow := rows.map (row rows)

def relabelTable (t : ℕ × Rows) : ℕ × List IndexedRow :=
  (t.1, relabel t.2)

@[simp] theorem relabelTable_denominator (t : ℕ × Rows) : (relabelTable t).1 = t.1 := rfl

@[simp] theorem relabel_length (rows : Rows) : (relabel rows).length = rows.length := by
  simp [relabel]

theorem relabel_get (rows : Rows) (i : Fin rows.length) :
    (relabel rows)[i.val]'(by simpa only [relabel_length] using i.isLt) =
    (aliceIndex rows rows[i.val].1, bobIndex rows rows[i.val].2.1,
      rows[i.val].2.2.1, rows[i.val].2.2.2) := by
  simp only [relabel, List.getElem_map, row]

theorem alice_lt (rows : Rows) (x : Word) (hx : x ∈ aliceColumn rows) :
    aliceIndex rows x < rows.length := by
  simpa only [aliceIndex, aliceColumn, List.length_map] using List.idxOf_lt_length_of_mem hx

theorem bob_lt (rows : Rows) (y : Word) (hy : y ∈ bobColumn rows) :
    bobIndex rows y < rows.length := by
  simpa only [bobIndex, bobColumn, List.length_map] using List.idxOf_lt_length_of_mem hy

theorem alice_decodes (rows : Rows) (x : Word) (hx : x ∈ aliceColumn rows) :
    (aliceColumn rows)[aliceIndex rows x]? = some x :=
  List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_of_mem hx, List.getElem_idxOf _⟩

theorem bob_decodes (rows : Rows) (y : Word) (hy : y ∈ bobColumn rows) :
    (bobColumn rows)[bobIndex rows y]? = some y :=
  List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_of_mem hy, List.getElem_idxOf _⟩

private theorem before_idxOf (xs : List Word) (x : Word) (i : ℕ)
    (h : i < xs.idxOf x) : xs[i]? ≠ some x := by
  intro hb
  obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hb
  have hMiss := List.not_of_lt_findIdx (p := fun z : Word => z == x) (xs := xs) h
  simp [he] at hMiss

theorem alice_is_first (rows : Rows) (x : Word) (hx : x ∈ aliceColumn rows) :
    (aliceColumn rows)[aliceIndex rows x]? = some x ∧
      ∀ i < aliceIndex rows x, (aliceColumn rows)[i]? ≠ some x :=
  ⟨alice_decodes rows x hx, before_idxOf (aliceColumn rows) x⟩

theorem bob_is_first (rows : Rows) (y : Word) (hy : y ∈ bobColumn rows) :
    (bobColumn rows)[bobIndex rows y]? = some y ∧
      ∀ i < bobIndex rows y, (bobColumn rows)[i]? ≠ some y :=
  ⟨bob_decodes rows y hy, before_idxOf (bobColumn rows) y⟩

theorem alice_eq_iff (rows : Rows) {x y : Word}
    (hx : x ∈ aliceColumn rows) (hy : y ∈ aliceColumn rows) :
    aliceIndex rows x = aliceIndex rows y ↔ x = y := by
  constructor
  · intro h
    exact Option.some.inj ((alice_decodes rows x hx).symm.trans
      ((congrArg (fun i => (aliceColumn rows)[i]?) h).trans (alice_decodes rows y hy)))
  · exact congrArg (aliceIndex rows)

theorem bob_eq_iff (rows : Rows) {x y : Word}
    (hx : x ∈ bobColumn rows) (hy : y ∈ bobColumn rows) :
    bobIndex rows x = bobIndex rows y ↔ x = y := by
  constructor
  · intro h
    exact Option.some.inj ((bob_decodes rows x hx).symm.trans
      ((congrArg (fun i => (bobColumn rows)[i]?) h).trans (bob_decodes rows y hy)))
  · exact congrArg (bobIndex rows)

def aliceEmbedding (rows : Rows) : {x // x ∈ aliceColumn rows} ↪ Fin rows.length where
  toFun x := ⟨aliceIndex rows x.val, alice_lt rows x.val x.property⟩
  inj' := fun x y h => Subtype.ext <|
    (alice_eq_iff rows x.property y.property).mp (congrArg Fin.val h)

def bobEmbedding (rows : Rows) : {y // y ∈ bobColumn rows} ↪ Fin rows.length where
  toFun y := ⟨bobIndex rows y.val, bob_lt rows y.val y.property⟩
  inj' := fun x y h => Subtype.ext <|
    (bob_eq_iff rows x.property y.property).mp (congrArg Fin.val h)

theorem row_eq_labels_iff (rows : Rows) {r s : TypedRow}
    (hr : r ∈ rows) (hs : s ∈ rows) :
    (row rows r).1 = (row rows s).1 ∧ (row rows r).2.1 = (row rows s).2.1 ↔
      r.1 = s.1 ∧ r.2.1 = s.2.1 := by
  exact and_congr
    (alice_eq_iff rows (List.mem_map_of_mem hr) (List.mem_map_of_mem hs))
    (bob_eq_iff rows (List.mem_map_of_mem hr) (List.mem_map_of_mem hs))

theorem row_index_lt (rows : Rows) {r : TypedRow} (hr : r ∈ rows) :
    (row rows r).1 < rows.length ∧ (row rows r).2.1 < rows.length :=
  ⟨alice_lt rows _ (List.mem_map_of_mem hr), bob_lt rows _ (List.mem_map_of_mem hr)⟩

private theorem binary_length {x b : ℕ} (h : x < 2 ^ b) : (encNat x).length ≤ b := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

/-- The actual emitted question words (canonical binary, no unary labels)
use at most the ceiling of the base-two logarithm of the table length. -/
theorem row_question_length (rows : Rows) {r : TypedRow} (hr : r ∈ rows) :
    (encNat (row rows r).1).length ≤ Nat.clog 2 rows.length ∧
      (encNat (row rows r).2.1).length ≤ Nat.clog 2 rows.length := by
  have h := row_index_lt rows hr
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) rows.length
  exact ⟨binary_length (h.1.trans_le hpow),
    binary_length (h.2.trans_le hpow)⟩

private theorem binary_length_of_le_mul_pow {x A D N : ℕ} (h : x < A * (N + 1) ^ D) :
    (encNat x).length ≤ Nat.size A + D * (Nat.log2 N + 1) := by
  have hN : N + 1 ≤ 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
  have hND := Nat.pow_le_pow_left hN D
  rw [← pow_mul, Nat.mul_comm] at hND
  apply binary_length
  calc
    x < A * (N + 1) ^ D := h
    _ ≤ A * 2 ^ (D * (Nat.log2 N + 1)) := Nat.mul_le_mul_left A hND
    _ < 2 ^ Nat.size A * 2 ^ (D * (Nat.log2 N + 1)) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self A) (by positivity)
    _ = 2 ^ (Nat.size A + D * (Nat.log2 N + 1)) := by rw [pow_add]

theorem row_question_length_of_size_bound (rows : Rows) {r : TypedRow} (hr : r ∈ rows)
    {A D N : ℕ} (hSize : rows.length ≤ A * (N + 1) ^ D) :
    (encNat (row rows r).1).length ≤ Nat.size A + D * (Nat.log2 N + 1) ∧
      (encNat (row rows r).2.1).length ≤ Nat.size A + D * (Nat.log2 N + 1) := by
  have h := row_index_lt rows hr
  exact ⟨binary_length_of_le_mul_pow (h.1.trans_le hSize),
    binary_length_of_le_mul_pow (h.2.trans_le hSize)⟩

theorem emitted_question_length (rows : Rows) {r : IndexedRow} (hr : r ∈ relabel rows) :
    (encNat r.1).length ≤ Nat.clog 2 rows.length ∧
      (encNat r.2.1).length ≤ Nat.clog 2 rows.length := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact row_question_length rows hs

theorem aliceColumn_polytime :
    ComputableInPolyTime aliceColumn rowsEncoding (encList encBits) := by
  unfold aliceColumn rowsEncoding typedRowEncoding
  exact ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)

theorem bobColumn_polytime :
    ComputableInPolyTime bobColumn rowsEncoding (encList encBits) := by
  unfold bobColumn rowsEncoding typedRowEncoding
  exact ComputableInPolyTime.map ((ComputableInPolyTime.snd _ _).fst')

private theorem wordIdxOf_compat (xs : List Word) (x : Word) :
    @List.idxOf Word instBEqOfDecidableEq x xs = xs.idxOf x := by
  apply congrArg (fun p : Word → Bool => xs.findIdx p)
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]

set_option maxHeartbeats 450000 in
-- Compose the two explicitly encoded list lookups and the untouched scalar fields.
theorem row_polytime :
    ComputableInPolyTime (fun p : Rows × TypedRow => row p.1 p.2)
      rowInputEncoding indexedRowEncoding := by
  let eC : (Fin 4 → Bool) ↪ List Bool := encPi encBool
  let eTail := encPair encBits (encPair eC encNat)
  have hRows : ComputableInPolyTime (fun p : Rows × TypedRow => p.1)
      rowInputEncoding rowsEncoding := ComputableInPolyTime.fst _ _
  have hRow : ComputableInPolyTime (fun p : Rows × TypedRow => p.2)
      rowInputEncoding (encPair encBits eTail) := ComputableInPolyTime.snd _ _
  have hX := hRow.fst'
  have hTail := hRow.snd'
  have hY := hTail.fst'
  have hEnd := hTail.snd'
  have hC := hEnd.fst'
  have hN := hEnd.snd'
  have hLeft : ComputableInPolyTime (fun p : Rows × TypedRow => aliceIndex p.1 p.2.1)
      rowInputEncoding encNat := by
    simpa only [Function.comp_def, wordIdxOf_compat, aliceIndex] using
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.idxOfWithInput (aliceColumn_polytime.comp hRows) hX)
  have hRight : ComputableInPolyTime (fun p : Rows × TypedRow => bobIndex p.1 p.2.2.1)
      rowInputEncoding encNat := by
    simpa only [Function.comp_def, wordIdxOf_compat, bobIndex] using
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.idxOfWithInput (bobColumn_polytime.comp hRows) hY)
  exact hLeft.prod (hRight.prod (hC.prod hN))

theorem relabel_polytime :
    ComputableInPolyTime relabel rowsEncoding indexedRowsEncoding :=
  ComputableInPolyTime.mapWithInput (ComputableInPolyTime.id' (encIn := rowsEncoding)) row_polytime

theorem relabelTable_polytime :
    ComputableInPolyTime relabelTable (encPair encNat rowsEncoding)
      (encPair encNat indexedRowsEncoding) :=
  (ComputableInPolyTime.fst encNat rowsEncoding).prod
    (relabel_polytime.comp (ComputableInPolyTime.snd encNat rowsEncoding))

end Papers.LowTotalDegree.ProjectionPCPNativeRelabel
