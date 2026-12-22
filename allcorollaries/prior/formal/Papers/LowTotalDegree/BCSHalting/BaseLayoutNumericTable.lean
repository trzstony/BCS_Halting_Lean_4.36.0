module

public import Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericConjugacy
public import Papers.LowTotalDegree.BCSHalting.PrecisionSignedCompiler
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-! Compile the ordered signed machine presentation to the keyed relator
table used by the numeric row reader. The dependent sum indices retain
the exact tags of the original realizations. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericTable

open Primrec Encodable Turing BaseLayoutNumericCodes BaseLayoutNumericConjugacy

abbrev Key (m : ℕ) := (Fin m ⊕ Fin 4) ⊕ Unit

def key (m i : ℕ) : ℕ :=
  if i < m then left (left i)
  else if i < m + 4 then left (right (i - m)) else right 0

theorem key_rec : Primrec₂ key := by
  exact Primrec.ite (nat_lt.comp snd fst) (left_rec.comp (left_rec.comp snd)) <|
    Primrec.ite (nat_lt.comp snd (nat_add.comp fst (const 4)))
      (left_rec.comp (right_rec.comp (nat_sub.comp snd fst))) (const (right 0))

def offset {m : ℕ} : Key m → ℕ
  | .inl (.inl i) => i
  | .inl (.inr i) => m + i
  | .inr _ => m + 4

theorem offset_lt {m : ℕ} (k : Key m) : offset k < m + 5 := by
  rcases k with (i | i) | u
  · exact i.isLt.trans (by omega)
  · have hi := i.isLt
    simp only [offset]
    omega
  · simp [offset]

theorem key_offset {m : ℕ} (k : Key m) : key m (offset k) = encode k := by
  rcases k with (i | i) | u
  · change key m i.val = _
    unfold key
    rw [ite_eq_left i.isLt]
    rfl
  · have hi : m + (i : ℕ) < m + 4 := Nat.add_lt_add_left i.isLt m
    simp only [offset, key, Nat.not_lt.mpr (Nat.le_add_right m i), ite_false, ite_eq_left hi,
      Nat.add_sub_cancel_left]
    rfl
  · cases u
    simp [key, offset, right]

def pack (L : List (List ℕ)) : Table :=
  (List.range L.length).map fun i => (key (L.length - 5) i, L.getD i [])

theorem pack_rec : Primrec pack :=
  list_map (list_range.comp list_length) <|
    ((key_rec.comp (nat_sub.comp (list_length.comp fst) (const 5)) snd).pair
      ((list_getD []).comp fst snd)).to₂

def blocks {m : ℕ} {A : Type} (R : Key m → A) : List A :=
  (List.ofFn fun i : Fin m => R (.inl (.inl i))) ++
  (List.ofFn fun i : Fin 4 => R (.inl (.inr i))) ++ [R (.inr ())]

@[simp] theorem blocks_length {m : ℕ} {A : Type} (R : Key m → A) :
    (blocks R).length = m + 5 := by simp [blocks]

private theorem blocks_at {m : ℕ} {A : Type} (R : Key m → A) (k : Key m) :
    (blocks R)[offset k]'(by rw [blocks_length]; exact offset_lt k) = R k := by
  rcases k with (i | i) | u
  · simp [blocks, offset, i.isLt]
  · fin_cases i <;> simp [blocks, offset]
  · cases u
    simp [blocks, offset]

private theorem exists_offset {m : ℕ} (i : ℕ) (hi : i < m + 5) :
    ∃ k : Key m, offset k = i := by
  by_cases a : i < m
  · exact ⟨.inl (.inl ⟨i, a⟩), rfl⟩
  by_cases b : i < m + 4
  · refine ⟨.inl (.inr ⟨i - m, by omega⟩), ?_⟩
    simp only [offset]
    omega
  · exact ⟨.inr (), by simp only [offset]; omega⟩

theorem pack_blocks {m : ℕ} (R : Key m → List ℕ) :
    ∀ a, a ∈ pack (blocks R) ↔ ∃ k, a = (encode k, R k) := by
  intro a
  simp only [pack, blocks_length, Nat.add_sub_cancel, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨k, rfl⟩ := exists_offset i hi
    refine ⟨k, Prod.ext (key_offset k) ?_⟩
    rw [List.getD_eq_getElem _ _ (by rwa [blocks_length]), blocks_at]
  · rintro ⟨k, rfl⟩
    refine ⟨offset k, offset_lt k, Prod.ext (key_offset k) ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [blocks_length]; exact offset_lt k), blocks_at]

private theorem lookup_of_unique {L : Table} {x : ℕ} {w : List ℕ}
    (hw : (x, w) ∈ L) (huniq : ∀ w', (x, w') ∈ L → w' = w) : L.lookup x = some w := by
  induction L with
  | nil => simp at hw
  | cons a L ih =>
    rcases a with ⟨y, v⟩
    by_cases he : x = y
    · subst y
      rw [List.lookup_cons_self, huniq v List.mem_cons_self]
    · rw [List.lookup_cons, show (x == y) = false by simp [he]]
      exact ih (by aesop) (fun w' h => huniq w' (List.mem_cons_of_mem _ h))

theorem lookup_pack_blocks {m : ℕ} (R : Key m → List ℕ) (k : Key m) :
    wordAt (pack (blocks R)) (encode k) = R k := by
  unfold wordAt
  rw [lookup_of_unique ((pack_blocks R _).2 ⟨k, rfl⟩)]
  · rfl
  · intro w hw
    obtain ⟨k', h⟩ := (pack_blocks R _).1 hw
    have he := encode_injective (congrArg Prod.fst h)
    subst k'
    exact congrArg Prod.snd h

theorem map_blocks {m : ℕ} {A B : Type} (R : Key m → A) (f : A → B) :
    (blocks R).map f = blocks (fun k => f (R k)) := by
  simp only [blocks, List.map_append, List.map_ofFn, Function.comp_def, List.map_cons, List.map_nil]

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def machineTable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : Table :=
  pack <| (PrecisionSignedCompiler.signed n k hk M u).1.map (List.map encode)

theorem machineTable_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (machineTable n k hk M) := by
  have hmap : Primrec (List.map (List.map (α := PrecisionSignedCompiler.Alphabet n) encode)) :=
    list_map .id ((list_map .id (Primrec.encode.comp snd).to₂).comp snd).to₂
  exact pack_rec.to_comp.comp (hmap.to_comp.comp
    (Computable.fst.comp (PrecisionSignedCompiler.signed_computable n k hk M)))

theorem machineTable_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    let R := MatrixMachineBase.signedRelators
      (n + 1) (PrecisionMachineChecks.checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    ∀ i, wordAt (machineTable n k hk M u) (encode i) = (R i).map encode := by
  dsimp only
  intro i
  have h := (PrecisionSignedCompiler.signed_exact n k hk M u).1
  unfold machineTable
  rw [h]
  change wordAt (pack ((blocks _).map (List.map encode))) _ = _
  rw [map_blocks, lookup_pack_blocks]

end Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericTable
