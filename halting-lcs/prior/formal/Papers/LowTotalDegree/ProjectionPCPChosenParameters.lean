module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitChosenField
public import Papers.LowTotalDegree.ProjectionPCPSecondLineDecode
public import Papers.LowTotalDegree.ProjectionPCPShortReadSetup
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-! The parameter and grid choices used by the actual projection game. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPChosenParameters

open ProjectionPCPFieldBitChosenField ProjectionPCPShortTables

abbrev F (n : ℕ) := GaloisField 2 (fieldBits n)

instance fieldFintype (n : ℕ) : Fintype (F n) := Fintype.ofFinite _

theorem outer_pos (n : ℕ) (hn : 2 < n) : 0 < outerDim n :=
  Nat.clog_pos (base_gt_one hn) (by omega)

theorem degree_pos (n : ℕ) (hn : 2 < n) : 0 < outerDegree n :=
  Nat.mul_pos (outer_pos n hn) (by have := base_gt_one hn; omega)

theorem cubic_lt (n : ℕ) : 3 * outerDegree n < 2 ^ innerDim n := by
  have h := Nat.le_pow_clog (show 1 < (2 : ℕ) by decide) (3 * outerDegree n + 1)
  exact h

theorem inner_two (n : ℕ) (hn : 2 < n) : 2 ≤ innerDim n := by
  apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
  have := degree_pos n hn
  norm_num
  omega

theorem inner_le_restriction (n : ℕ) : innerDim n ≤ restrictionDegree n := by
  unfold restrictionDegree
  calc
    innerDim n = innerDim n * 1 := (mul_one _).symm
    _ ≤ innerDim n * 2 ^ (innerDim n - 1) := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))

theorem cubic_le_restriction (n : ℕ) (hn : 2 < n) :
    3 * outerDegree n ≤ restrictionDegree n := by
  have h := inner_two n hn
  have hp : 2 ^ innerDim n = 2 * 2 ^ (innerDim n - 1) := by
    rw [show innerDim n = (innerDim n - 1) + 1 by omega, pow_succ']
    congr 2
  exact (cubic_lt n).le.trans (hp ▸ Nat.mul_le_mul_right _ h)

theorem bits_two (n : ℕ) : 2 ≤ fieldBits n := by
  apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
  have h₁ : 3200 * (restrictionDegree n + 1) ≤ request n := le_max_left _ _
  norm_num
  omega

theorem card_field (n : ℕ) : Fintype.card (F n) = fieldSize n := by
  simpa only [fieldSize, Nat.card_eq_fintype_card] using
    GaloisField.card 2 (fieldBits n) (by have := bits_two n; omega)

theorem grid_le_field (n : ℕ) (hn : 2 < n) : base n ≤ fieldSize n := by
  have hm : 1 ≤ outerDim n := outer_pos n hn
  have hh := base_gt_one hn
  have hd : base n - 1 ≤ outerDegree n := by
    exact (one_mul (base n - 1)).symm.trans_le (Nat.mul_le_mul_right _ hm)
  have hD := cubic_le_restriction n hn
  have hr : 3200 * (restrictionDegree n + 1) ≤ fieldSize n :=
    (le_max_left _ _).trans (request_le_field n)
  omega

theorem card_large (n : ℕ) : 4 < Fintype.card (F n) := by
  rw [card_field]
  have hr : 3200 * (restrictionDegree n + 1) ≤ fieldSize n :=
    (le_max_left _ _).trans (request_le_field n)
  omega

theorem field_decode (n : ℕ) : 3200 * (innerDim n + 1) ≤ Fintype.card (F n) := by
  rw [card_field]
  have hr : 3200 * (restrictionDegree n + 1) ≤ fieldSize n :=
    (le_max_left _ _).trans (request_le_field n)
  have := inner_le_restriction n
  omega

theorem field_decode_restriction (n : ℕ) :
    3200 * (ProjectionPCPSecondLineDecode.outerDegree (innerDim n) + 1) ≤
      Fintype.card (F n) := by
  rw [card_field]
  exact (le_max_left _ _).trans (request_le_field n)

theorem ambient_grid (n : ℕ) (hn : 2 < n) :
    n ≤ Fintype.card (Fin (outerDim n) → Fin (base n)) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.le_pow_clog (base_gt_one hn) n

def place {V : Type} [Fintype V] (n : ℕ) (hn : 2 < n) (hV : Fintype.card V ≤ n) :
    V ↪ (Fin (outerDim n) → Fin (base n)) :=
  (Function.Embedding.nonempty_of_card_le (hV.trans (ambient_grid n hn))).some

def labels (n : ℕ) : F n ≃ Fin (fieldSize n) :=
  Fintype.equivFinOfCardEq (card_field n)

def grid (n : ℕ) (hn : 2 < n) : Fin (base n) ↪ F n :=
  (Fin.castLEEmb (grid_le_field n hn)).trans (labels n).symm.toEmbedding

def points3 (n : ℕ) : Fin 3 ↪ F n :=
  (Fin.castLEEmb (show 3 ≤ fieldSize n from by
    rw [← card_field n]
    have := card_large n
    omega)).trans (labels n).symm.toEmbedding

def points4 (n : ℕ) : Fin 4 ↪ F n :=
  (Fin.castLEEmb (show 4 ≤ fieldSize n from by
    rw [← card_field n]
    exact (card_large n).le)).trans (labels n).symm.toEmbedding

def basis (n : ℕ) : F n ≃ₗ[Bit] (Fin (fieldBits n) → Bit) :=
  (Module.finBasisOfFinrankEq Bit (F n)
    (GaloisField.finrank 2 (by have := bits_two n; omega))).equivFun

theorem read_exists (n : ℕ) :
    ∃ linRead : F n →ₗ[Bit] Bit, linRead 1 = 1 :=
  ProjectionPCPShortReadSetup.exists_read (basis n)

end Papers.LowTotalDegree.ProjectionPCPChosenParameters
