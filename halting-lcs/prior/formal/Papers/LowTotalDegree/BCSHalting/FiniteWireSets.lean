module

public import Papers.LowTotalDegree.BCSHalting.FiniteWireCodes
import all Mathlib.Logic.Equiv.Multiset

/-! A finite set on the wire is its deduplicated, sorted list of exact element
codes, then list-encoded. This agrees with Mathlib's actual Finset instance. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteWireSets

open Primrec Encodable FiniteWireCodes

def setCode (L : List ℕ) : ℕ := encode (canonicalCodes L)

theorem setCode_rec : Primrec setCode :=
  Primrec.encode.comp canonicalCodes_rec

private theorem encode_map_encode {A : Type} [Encodable A] (w : List A) :
    encode (w.map encode) = encode w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, encode_list_cons, encode_nat, ih]

theorem setCode_exact {A : Type} [Encodable A] {s : Finset A} {L : List ℕ}
    (h : ∀ z, z ∈ L ↔ ∃ a ∈ s, z = encode a) :
    setCode L = encode s := by
  let r : A → A → Prop := fun a b => encode a ≤ encode b
  have : Std.Antisymm r :=
    ⟨fun _ _ h₁ h₂ => encode_injective (le_antisymm h₁ h₂)⟩
  have hn₁ : (canonicalCodes L).Nodup :=
    (List.perm_insertionSort (· ≤ ·) _).nodup_iff.mpr (List.nodup_dedup _)
  have hn₂ : ((s.sort r).map encode).Nodup := (Finset.sort_nodup _ _).map encode_injective
  have hp : List.Perm (canonicalCodes L) ((s.sort r).map encode) := by
    apply (List.perm_ext_iff_of_nodup hn₁ hn₂).2
    intro z
    rw [canonicalCodes, List.mem_insertionSort, List.mem_dedup, h z]
    simp only [List.mem_map, Finset.mem_sort, eq_comm]
  have hs₁ : (canonicalCodes L).Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) _
  have hs₂ : ((s.sort r).map encode).Pairwise (· ≤ ·) :=
    List.Pairwise.map _ (fun _ _ hab => hab) (Finset.pairwise_sort _ _)
  have he := hp.eq_of_pairwise' hs₁ hs₂
  unfold setCode
  rw [he, encode_map_encode]
  rfl

end Papers.LowTotalDegree.BCSHalting.FiniteWireSets
