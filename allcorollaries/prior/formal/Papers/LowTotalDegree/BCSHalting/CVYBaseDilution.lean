module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseGeometry
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! An explicit dimension-independent dilution bound for a polynomial
prefix error budget, using the complete fixed-weight slice. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Finset
open scoped BigOperators Nat

variable {k J B : ℕ}

theorem prefixSet_size (initial : Finset (Binary k)) :
    (prefixSet initial).card ≤ initial.card * (k + 1) := by
  unfold prefixSet
  refine card_erase_le.trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ initial, (k + 1) := by
      apply sum_le_sum
      intro v _
      exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    _ = _ := sum_const_nat (fun _ _ => rfl)

theorem base_card_pos (initial : Finset (Binary k)) (hk : 0 < k) (hJ : 1 ≤ J) :
    0 < (baseGenerators initial J).card :=
  card_pos.mpr ⟨standard ⟨0, hk⟩, standard_mem_base initial hJ _⟩

/-- A count by subsets computes the exact number of weight-J vectors
contained in the enlarged generator set. -/
theorem choose_le_base_card (initial : Finset (Binary k)) (hJ : 1 ≤ J) :
    k.choose J ≤ (baseGenerators initial J).card := by
  classical
  let f : Finset (Fin k) → Binary k := fun s i => if i ∈ s then 1 else 0
  have hs (s : Finset (Fin k)) : support (f s) = s := by
    ext i
    rw [mem_support]
    by_cases h : i ∈ s <;> simp [f, h]
  have hf : Function.Injective f := by
    intro s t h
    rw [← hs s, ← hs t, h]
  let c : Finset (Finset (Fin k)) := (univ : Finset (Fin k)).powersetCard J
  have hc : c.card = k.choose J := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hsub : c.image f ⊆ baseGenerators initial J := by
    intro x hx
    obtain ⟨s, hs', rfl⟩ := mem_image.mp hx
    have hw : weight (f s) = J := by
      rw [weight, hs]
      exact (mem_powersetCard.mp hs').2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by rw [hw]; exact ⟨hJ, le_rfl⟩⟩)
  rw [← hc, ← card_image_of_injective c hf]
  exact card_le_card hsub

/-- Uniform normalization by the enlarged generator set absorbs any
polynomial prefix budget of degree at most J. The same bound covers
small k without a separate nonuniform constant. -/
theorem polynomial_prefix_dilution (initial : Finset (Binary k)) (hk : 0 < k)
    (hJ : 1 ≤ J) (hBJ : B ≤ J) :
    (k : ℝ) ^ B / (baseGenerators initial J).card ≤
      (2 * (J : ℝ)) ^ B + 2 ^ J * (J.factorial : ℝ) := by
  have hcard : 0 < ((baseGenerators initial J).card : ℝ) := by
    exact_mod_cast base_card_pos initial hk hJ
  have hlarge := choose_le_base_card (k := k) initial hJ
  by_cases h : k < 2 * J
  · have hkJ : (k : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast h.le
    have hc : (1 : ℝ) ≤ (baseGenerators initial J).card := by
      exact_mod_cast base_card_pos initial hk hJ
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hkJ B
    apply (div_le_self (by positivity) hc).trans (hpow.trans _)
    exact le_add_of_nonneg_right (by positivity)
  · have hkJ : 2 * J ≤ k := by omega
    have hsmall : ((k : ℝ) / 2) ≤ (k + 1 - J : ℕ) := by
      have hn : J ≤ k + 1 := by omega
      rw [Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]
      have hh : (2 : ℝ) * J ≤ k := by exact_mod_cast hkJ
      linarith
    have hfac : 0 < (J.factorial : ℝ) := by positivity
    have hchoose := Nat.pow_le_choose (α := ℝ) J k
    have hp : ((k : ℝ) / 2) ^ J / (J.factorial : ℝ) ≤
        (baseGenerators initial J).card := by
      calc
        _ ≤ ((k + 1 - J : ℕ) : ℝ) ^ J / (J.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsmall J) hfac.le
        _ ≤ (k.choose J : ℝ) := hchoose
        _ ≤ _ := by exact_mod_cast hlarge
    have he : (k : ℝ) ^ J ≤ 2 ^ J * (J.factorial : ℝ) * (baseGenerators initial J).card := by
      rw [div_pow, div_div] at hp
      have hh := (div_le_iff₀ (show 0 < (2 : ℝ) ^ J * (J.factorial : ℝ) by positivity)).mp hp
      exact hh.trans_eq (mul_comm _ _)
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hm := (pow_le_pow_right₀ hk₁ hBJ).trans he
    exact ((div_le_iff₀ hcard).mpr hm).trans (le_add_of_nonneg_left (by positivity))

end Papers.LowTotalDegree.BCSHalting.CVYBase
