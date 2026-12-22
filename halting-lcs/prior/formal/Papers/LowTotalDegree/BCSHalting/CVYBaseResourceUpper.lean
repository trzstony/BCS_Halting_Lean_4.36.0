module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseDilution
public import Papers.LowTotalDegree.BCSHalting.CVYBaseInitial
public import Papers.LowTotalDegree.BCSHalting.CVYBaseWeightLaw
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! Polynomial upper bounds for the actual bounded-length generator set
and the space of all signed words of length at most four on that set. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Finset CVY CVYFullWordWalk

variable {k : ℕ}

theorem lowWeight_card_upper (J : ℕ) : (lowWeight (k := k) J).card ≤ (J + 1) * (k + 1) ^ J := by
  let W (h : ℕ) := (univ : Finset (Binary k)).filter fun v => weight v = h
  have hSub : lowWeight (k := k) J ⊆ (range (J + 1)).biUnion W := by
    intro v hv
    have hw := (mem_filter.mp hv).2.2
    exact mem_biUnion.mpr ⟨weight v, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card hSub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ range (J + 1), (k + 1) ^ J := by
      apply sum_le_sum
      intro h hh
      have hc : (W h).card = k.choose h := by
        rw [← Fintype.card_coe]
        have e : ↑(W h) ≃ weightSlice k h := Equiv.subtypeEquivRight fun v => by simp [W]
        rw [Fintype.card_congr e]
        exact weightSlice_card
      rw [hc]
      refine (Nat.choose_le_pow k h).trans ((Nat.pow_le_pow_left (Nat.le_succ k) _).trans ?_)
      exact Nat.pow_le_pow_right (Nat.succ_pos k) (by have hhr := mem_range.mp hh; omega)
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl), card_range]

theorem baseGenerators_poly_upper (initial : Finset (Binary k)) (J a : ℕ) (hk : 0 < k)
    (hi : initial.card ≤ (k + 1) ^ a) :
    (baseGenerators initial J).card ≤ (k + 1) ^ (a + 2 * J + 2) := by
  let x := k + 1
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hp : (prefixSet initial).card ≤ x ^ (a + 1) := by
    exact (prefixSet_size initial).trans
      ((Nat.mul_le_mul_right _ hi).trans_eq (by rw [pow_add, pow_one]))
  have hJ : J + 1 ≤ x ^ J := (Nat.succ_le_of_lt J.lt_two_pow_self).trans (Nat.pow_le_pow_left hx _)
  have hL : (lowWeight (k := k) J).card ≤ x ^ (2 * J) := by
    refine (lowWeight_card_upper J).trans ((Nat.mul_le_mul_right _ hJ).trans_eq ?_)
    rw [two_mul, pow_add]
  let t := a + 2 * J + 1
  have hp' : (prefixSet initial).card ≤ x ^ t :=
    hp.trans (Nat.pow_le_pow_right (by omega) (by dsimp [t]; omega))
  have hL' : (lowWeight (k := k) J).card ≤ x ^ t :=
    hL.trans (Nat.pow_le_pow_right (by omega) (by dsimp [t]; omega))
  calc
    _ ≤ (prefixSet initial).card + (lowWeight (k := k) J).card := card_union_le _ _
    _ ≤ x ^ t + x ^ t := Nat.add_le_add hp' hL'
    _ ≤ x ^ t * x := by
      rw [← Nat.mul_two]
      exact Nat.mul_le_mul_left _ hx
    _ = _ := by rw [← pow_succ]

theorem short_word_space_card (A : Type) [Fintype A] [Nonempty A] :
    Fintype.card (Σ d : Fin 5, Fin d.val → Letter A) ≤ 5 * (2 * Fintype.card A) ^ 4 := by
  rw [Fintype.card_sigma]
  have h (d : Fin 5) : Fintype.card (Fin d.val → Letter A) ≤ (2 * Fintype.card A) ^ 4 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Letter, Fintype.card_prod, Fintype.card_bool]
    rw [Nat.mul_comm (Fintype.card A) 2]
    exact Nat.pow_le_pow_right (Nat.mul_pos (by decide) Fintype.card_pos) (by omega)
  calc
    _ ≤ ∑ _ : Fin 5, (2 * Fintype.card A) ^ 4 := sum_le_sum fun d _ => h d
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl), card_univ, Fintype.card_fin]

theorem generator_word_count_poly (m r k a : ℕ) (hk : 0 < k)
    (hm : m ≤ (k + 1) ^ a) (hr : r ≤ 5 * (2 * m) ^ 4) :
    m + r ≤ (k + 1) ^ (4 * (a + 1) + 4) := by
  let x := k + 1
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hTwo : 2 * m ≤ x ^ (a + 1) := by
    rw [pow_succ, Nat.mul_comm (x ^ a) x]
    exact Nat.mul_le_mul hx hm
  have hFive : 5 ≤ x ^ 3 :=
    (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hx _)
  let t := 4 * (a + 1) + 3
  have hR : r ≤ x ^ t := by
    refine hr.trans ((Nat.mul_le_mul hFive (Nat.pow_le_pow_left hTwo 4)).trans_eq ?_)
    dsimp [t]
    rw [← pow_mul, Nat.mul_comm (a + 1) 4, ← pow_add, Nat.add_comm 3]
  have hm' : m ≤ x ^ t :=
    hm.trans (Nat.pow_le_pow_right (by omega) (by dsimp [t]; omega))
  calc
    _ ≤ x ^ t + x ^ t := Nat.add_le_add hm' hR
    _ ≤ x ^ t * x := by
      rw [← Nat.mul_two]
      exact Nat.mul_le_mul_left _ hx
    _ = _ := by rw [← pow_succ]

def shortWordCode {A : Type} (w : Word A) (h : w.length ≤ 4) : Σ d : Fin 5, Fin d.val → Letter A :=
  ⟨⟨w.length, Nat.lt_succ_of_le h⟩, w.get⟩

theorem shortWordCode_decode {A : Type} (w : Word A) (h : w.length ≤ 4) :
    List.ofFn (shortWordCode w h).2 = w := List.ofFn_get w

section Concrete

variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

set_option exponentiation.threshold 2048 in
theorem concreteBase_generator_poly (hk : 0 < k) (J : ℕ) :
    (baseGenerators (concreteInitialVectors k) J).card ≤ (k + 1) ^ (6 * 862 + 2 * J + 2) := by
  apply baseGenerators_poly_upper _ _ _ hk
  let x := k + 1
  have hx : 2 ≤ x := by dsimp [x]; omega
  have h32 : 32 ≤ x ^ 5 := (by decide : 32 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left hx _)
  have hp : 2 * bitPaddedCount k ≤ 32 * k := by
    have hh : bitPaddedCount k ≤ 16 * k := by
      unfold bitPaddedCount
      exact max_le (by omega) (by omega)
    omega
  have hh : 32 * k ≤ x ^ 6 := by
    change 32 * k ≤ x ^ 5 * x
    exact Nat.mul_le_mul h32 (Nat.le_succ k)
  calc
    _ ≤ (2 * bitPaddedCount k) ^ 862 := concreteInitialLabels_polynomial k
    _ ≤ (x ^ 6) ^ 862 := Nat.pow_le_pow_left (hp.trans hh) _
    _ = _ := by rw [← pow_mul]

end Concrete

end Papers.LowTotalDegree.BCSHalting.CVYBase
