module

public import Papers.LowTotalDegree.BCSHalting.WeightedHilbertAngles
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

/-! Exact uniform-coordinate laws for ordered distinct-index tuples
and their intersection probabilities in the fixed-span angle proof. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.UniformTupleCollisions

open Finset WeightedHilbertAngles
open scoped BigOperators

variable {K L X : Type*} [Fintype K] [Fintype L] [Fintype X]

def weight (K X : Type*) [Fintype K] [Fintype X] [Fintype (K ↪ X)] : ℝ :=
  (Fintype.card (K ↪ X) : ℝ)⁻¹

theorem weight_nonneg (K X : Type*) [Fintype K] [Fintype X] [Fintype (K ↪ X)] :
    0 ≤ weight K X := by unfold weight; positivity

theorem weight_sum (K X : Type*) [Fintype K] [Fintype X] [Fintype (K ↪ X)]
    [Nonempty (K ↪ X)] : (∑ _ : K ↪ X, weight K X) = 1 := by
  simp only [sum_const, card_univ, nsmul_eq_mul, weight]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

variable [Fintype (K ↪ X)] [Fintype (L ↪ X)]

def columnMass (a : K) (x : X) : ℝ := by
  classical
  exact ∑ f : K ↪ X, weight K X * (if f a = x then 1 else 0)

/-- The position of one coordinate in a uniform ordered injection is
uniform on the entire target, without replacement across coordinates. -/
theorem columnMass_eq [Nonempty (K ↪ X)] (a : K) (x : X) :
    columnMass a x = 1 / (Fintype.card X : ℝ) := by
  classical
  have hSame (y : X) : columnMass a x = columnMass a y := by
    unfold columnMass
    apply Fintype.sum_equiv ((Equiv.refl K).embeddingCongr (Equiv.swap x y))
    intro f
    have h : f a = x ↔ Equiv.swap x y (f a) = y := by
      calc
        _ ↔ Equiv.swap x y (f a) = Equiv.swap x y x :=
          (Equiv.apply_eq_iff_eq (Equiv.swap x y)).symm
        _ ↔ _ := by rw [Equiv.swap_apply_left]
    change (weight K X * (if f a = x then 1 else 0)) =
      weight K X * (if Equiv.swap x y (f a) = y then 1 else 0)
    simp only [h]
  have hSum : (∑ y : X, columnMass a y) = 1 := by
    unfold columnMass
    rw [sum_comm]
    simp only [← mul_sum, sum_ite_eq, mem_univ, ite_true, mul_one, weight_sum]
  have hp : (Fintype.card X : ℝ) ≠ 0 := by
    let _ : Nonempty X := ⟨x⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (eq_div_iff hp).mpr
  simpa only [← hSame _, sum_const, card_univ, nsmul_eq_mul, mul_comm] using hSum

theorem indicator_union {T : Type*} [Fintype T] (P : T → Prop) [DecidablePred P]
    [Decidable (∃ t, P t)] :
    (if ∃ t, P t then (1 : ℝ) else 0) ≤ ∑ t, if P t then 1 else 0 := by
  by_cases h : ∃ t, P t
  · obtain ⟨t, ht⟩ := h
    rw [ite_eq_left ⟨t, ht⟩]
    have hh := single_le_sum (f := fun s => if P s then (1 : ℝ) else 0)
      (fun s _ => by split <;> norm_num) (mem_univ t)
    rwa [ite_eq_left ht] at hh
  · rw [ite_eq_right h]
    exact sum_nonneg fun s _ => by split <;> norm_num

/-- A fixed column belongs to an ordered (k)-tuple with probability
at most (k/m). This proof only uses the one-coordinate marginals. -/
theorem hit_column [Nonempty (K ↪ X)] [DecidableEq X] (x : X) :
    (∑ f : K ↪ X, weight K X * (if ∃ a, f a = x then 1 else 0)) ≤
      (Fintype.card K : ℝ) / Fintype.card X := by
  classical
  calc
    _ ≤ ∑ f : K ↪ X, ∑ a, weight K X * (if f a = x then 1 else 0) := by
      apply sum_le_sum
      intro f _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (indicator_union (fun a => f a = x)) (weight_nonneg K X)
    _ = _ := by
      rw [sum_comm]
      have hc (a : K) : (∑ f : K ↪ X, weight K X * (if f a = x then 1 else 0)) =
          columnMass a x := by
        unfold columnMass
        apply sum_congr rfl
        intro f _
        by_cases h : f a = x <;> simp only [h, ite_true, ite_false]
      simp only [hc, columnMass_eq, sum_const, card_univ, nsmul_eq_mul, mul_one_div]

/-- Two independently uniform ordered tuples of lengths (k,ell)
intersect with probability at most (kell/m). -/
theorem intersection_bound [Nonempty (K ↪ X)] [Nonempty (L ↪ X)] :
    badMass (fun _ : K ↪ X => weight K X) (fun _ : L ↪ X => weight L X)
        (fun f g => ∃ a : K, ∃ b : L, f a = g b) ≤
      (Fintype.card K : ℝ) * Fintype.card L / Fintype.card X := by
  classical
  unfold badMass
  calc
    _ ≤ ∑ f : K ↪ X, weight K X * ∑ a : K, ∑ g : L ↪ X,
        weight L X * (if ∃ b : L, g b = f a then 1 else 0) := by
      apply sum_le_sum
      intro f _
      rw [← sum_comm (s := (univ : Finset (L ↪ X))), mul_sum]
      apply sum_le_sum
      intro g _
      rw [← mul_sum, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (weight_nonneg K X) (weight_nonneg L X))
      by_cases hx : ∃ a : K, ∃ b : L, f a = g b
      · obtain ⟨a, b, hab⟩ := hx
        rw [ite_eq_left ⟨a, b, hab⟩]
        have hOne := single_le_sum (f := fun a : K => if ∃ b : L, g b = f a then (1 : ℝ) else 0)
          (fun _ _ => by split <;> norm_num) (mem_univ a)
        rwa [ite_eq_left ⟨b, hab.symm⟩] at hOne
      · rw [ite_eq_right hx]
        exact sum_nonneg fun _ _ => by split <;> norm_num
    _ ≤ ∑ _ : K ↪ X, weight K X *
          ((Fintype.card K : ℝ) * Fintype.card L / Fintype.card X) := by
      apply sum_le_sum
      intro f _
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg K X)
      calc
        _ ≤ ∑ _ : K, (Fintype.card L : ℝ) / Fintype.card X := by
          exact sum_le_sum fun a _ => hit_column (K := L) (f a)
        _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_div_assoc]
    _ = _ := by simp only [← sum_mul, weight_sum, one_mul]

end Papers.LowTotalDegree.BCSHalting.UniformTupleCollisions
