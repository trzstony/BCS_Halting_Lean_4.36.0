module

public import Papers.LowTotalDegree.BCSHalting.CVYBitSampler
public import Mathlib.Data.Fin.Embedding
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! Exact dimension and characteristic-two field choices for the CVY bit game.
These results provide the grid capacity and the minimum power-of-two field,
without asserting asymptotic size bounds. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

def bitPaddedCount (k : ℕ) : ℕ := max 16 k
def bitGridSide (k : ℕ) : ℕ := Nat.clog 2 (bitPaddedCount k)
def bitOuterDim (k : ℕ) : ℕ := Nat.clog (bitGridSide k) (bitPaddedCount k)
def bitOuterDegree (k : ℕ) : ℕ := bitOuterDim k * (bitGridSide k - 1)
def bitInnerDim (k : ℕ) : ℕ := bitLiftWidth (bitOuterDegree k)
def bitOuterTestDegree (k : ℕ) : ℕ := bitLiftBound (bitOuterDegree k)

theorem bitGridSide_ge_four (k : ℕ) : 4 ≤ bitGridSide k := by
  apply Nat.succ_le_of_lt
  exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (lt_of_lt_of_le (by decide : 2 ^ 3 < 16) (le_max_left 16 k))

theorem bitOuterDim_pos (k : ℕ) : 0 < bitOuterDim k := by
  apply Nat.clog_pos
  · have := bitGridSide_ge_four k
    omega
  · exact lt_of_lt_of_le (by decide : 1 < 16) (le_max_left 16 k)

theorem bitOuterDegree_pos (k : ℕ) : 0 < bitOuterDegree k := by
  have := bitGridSide_ge_four k
  exact Nat.mul_pos (bitOuterDim_pos k) (by omega)

theorem bitInnerDim_pos (k : ℕ) : 0 < bitInnerDim k := by
  have := bitOuterDegree_pos k
  exact Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < bitOuterDegree k + 1)

theorem bitGridCapacity (k : ℕ) : k ≤ bitGridSide k ^ bitOuterDim k := by
  have hs : 1 < bitGridSide k := by have := bitGridSide_ge_four k; omega
  exact (le_max_right 16 k).trans (Nat.le_pow_clog hs _)

noncomputable def concreteGridLabels (k : ℕ) :
    Fin k ↪ (Fin (bitOuterDim k) → Fin (bitGridSide k)) :=
  (Fin.castLEEmb (bitGridCapacity k)).trans finFunctionFinEquiv.symm.toEmbedding

/-- The outer field requirement in the paper. 3200 is the available absolute
line-test constant but this definition is parameterized by it. -/
def bitFieldTarget (C k : ℕ) : ℕ :=
  max (bitGridSide k) (max (4 * (bitOuterTestDegree k + 1)) (C * (bitOuterTestDegree k + 1)))

def bitFieldExponent (C k : ℕ) : ℕ := Nat.clog 2 (bitFieldTarget C k)

abbrev BitField (C k : ℕ) := GaloisField 2 (bitFieldExponent C k)

theorem bitFieldExponent_pos (C k : ℕ) : 0 < bitFieldExponent C k := by
  apply Nat.clog_pos (by decide : 1 < 2)
  have hg := bitGridSide_ge_four k
  exact lt_of_lt_of_le (by omega : 1 < bitGridSide k) (le_max_left ..)

theorem bitFieldExponent_le_iff (C k e : ℕ) :
    bitFieldExponent C k ≤ e ↔ bitFieldTarget C k ≤ 2 ^ e :=
  Nat.clog_le_iff_le_pow (by decide : 1 < 2)

theorem bitFieldTarget_le (C k : ℕ) : bitFieldTarget C k ≤ 2 ^ bitFieldExponent C k :=
  Nat.le_pow_clog (by decide : 1 < 2) _

theorem bitField_card (C k : ℕ) : Nat.card (BitField C k) = 2 ^ bitFieldExponent C k :=
  GaloisField.card 2 _ (Nat.ne_of_gt (bitFieldExponent_pos C k))

theorem bitField_bounds (C k : ℕ) [Fintype (BitField C k)] :
    bitGridSide k ≤ Fintype.card (BitField C k) ∧
    4 * (bitOuterTestDegree k + 1) ≤ Fintype.card (BitField C k) ∧
    C * (bitOuterTestDegree k + 1) ≤ Fintype.card (BitField C k) := by
  rw [← Nat.card_eq_fintype_card, bitField_card]
  have hu := bitFieldTarget_le C k
  exact ⟨(le_max_left ..).trans hu,
    (le_max_left ..).trans ((le_max_right ..).trans hu),
    (le_max_right ..).trans ((le_max_right ..).trans hu)⟩

noncomputable def concreteGridNodes (C k : ℕ) [Fintype (BitField C k)] :
    Fin (bitGridSide k) ↪ BitField C k :=
  (Fin.castLEEmb (bitField_bounds C k).1).trans (Fintype.equivFin (BitField C k)).symm.toEmbedding

theorem exists_bitFunctional (F : Type) [Field F] [Algebra Bit F] :
    ∃ lambda : F →ₗ[Bit] Bit, lambda 1 = 1 := by
  obtain ⟨lambda, _, hone⟩ :=
    LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule Bit F) →ₗ[Bit] Bit)
      (show (1 : F) ∉ (⊥ : Submodule Bit F) from by simp) (1 : Bit)
  exact ⟨lambda, hone⟩

noncomputable def concreteBitFunctional (C k : ℕ) : BitField C k →ₗ[Bit] Bit :=
  (exists_bitFunctional (BitField C k)).choose

theorem concreteBitFunctional_one (C k : ℕ) : concreteBitFunctional C k 1 = 1 :=
  (exists_bitFunctional (BitField C k)).choose_spec

theorem bitCoefficient_card (C k : ℕ) [Fintype (BitField C k)] :
    Fintype.card (Coefficients (BitField C k) (bitInnerDim k)) =
      2 ^ (bitFieldExponent C k * (bitInnerDim k + 1)) := by
  rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, bitField_card, pow_mul]

end Papers.LowTotalDegree.BCSHalting.CVY
