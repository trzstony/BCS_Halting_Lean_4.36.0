module

public import Papers.LowTotalDegree.BCSHalting.FiniteWireCodes
public import Papers.LowTotalDegree.BCSHalting.PrecisionWordComputability
import Mathlib.Data.List.GetD

/-! Finite tuples use Mathlib's dependent Fin encoding. The index at each
position is part of the wire code, even when the coordinate type is constant. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteWireTupleCodes

open Primrec Encodable FiniteWireCodes
open ExecutableTrueIdentities PrecisionWordComputability

def indexed (L : List ℕ) : List ℕ :=
  (List.range L.length).map (fun i => Nat.pair i (L.getD i 0))

theorem indexed_rec : Primrec indexed :=
  list_map (list_range.comp list_length)
    ((Primrec₂.natPair.comp snd ((list_getD 0).comp fst snd)).to₂)

def tupleCodes (L : List ℕ) (n : ℕ) : List ℕ :=
  (exactWords L n).map (fun w => encode (indexed w))

theorem tupleCodes_rec : Primrec₂ tupleCodes :=
  list_map exactWords_rec ((Primrec.encode.comp indexed_rec).comp snd).to₂

private theorem encode_map_encode {A : Type} [Encodable A] (w : List A) :
    encode (w.map encode) = encode w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, encode_list_cons, encode_nat, ih]

theorem tuple_code_eq {A : Type} [Encodable A] {n : ℕ} (f : Fin n → A) :
    encode f = encode (indexed (List.ofFn fun i => encode (f i))) := by
  let g (i : Fin n) : Σ _ : Fin n, A := ⟨i, f i⟩
  change encode (List.Vector.ofFn g).toList = _
  rw [List.Vector.toList_ofFn, ← encode_map_encode]
  congr 1
  apply List.ext_getElem
  · simp [indexed]
  · intro i hi₁ hi₂
    have hi : i < n := by simpa using hi₁
    simp only [indexed, List.getElem_map, List.getElem_range, List.getElem_ofFn, List.length_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    rw [List.getElem_ofFn]
    rfl

theorem tupleCodes_cover {A : Type} [Encodable A] {L : List ℕ} (hL : Covers L A)
    (n : ℕ) : Covers (tupleCodes L n) (Fin n → A) := by
  intro z
  constructor
  · intro hz
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hlen, hmem⟩ := (mem_exactWords L n l).1 hl
    let v (i : Fin n) := l.get (Fin.cast hlen.symm i)
    have hv (i : Fin n) : v i ∈ L := hmem _ (List.get_mem _ _)
    choose f hf using fun i => (hL (v i)).1 (hv i)
    refine ⟨f, ?_⟩
    rw [tuple_code_eq]
    congr 2
    subst n
    exact (List.ofFn_get l).symm.trans (congrArg List.ofFn (funext hf))
  · rintro ⟨f, rfl⟩
    rw [tuple_code_eq]
    apply List.mem_map.mpr
    refine ⟨_, (mem_exactWords L n _).2 ⟨List.length_ofFn, ?_⟩, rfl⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (hL _).2 ⟨f i, rfl⟩

end Papers.LowTotalDegree.BCSHalting.FiniteWireTupleCodes
