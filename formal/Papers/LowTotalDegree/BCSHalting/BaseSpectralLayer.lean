module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! A finite layer-cake formula for the diagonal spectral cuts of the
nonnegative Schmidt square. It proves the exact cut marginals and
pair-cut measures, avoiding analytic integration over thresholds. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseSpectralLayer

open Finset
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

def positives (q : I → ℝ) : Finset I := Finset.univ.filter (fun i => 0 < q i)

def bit (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

omit [Fintype I] in
theorem bit_nonneg (S : Finset I) (i : I) : 0 ≤ bit S i := by unfold bit; split <;> norm_num

omit [Fintype I] in
theorem bit_le (S : Finset I) {i j : I} (h : i ∈ S → j ∈ S) : bit S i ≤ bit S j := by
  by_cases hi : i ∈ S
  · simp [bit, hi, h hi]
  · simpa only [bit, ite_eq_right hi] using bit_nonneg S j

/-- A nonnegative finite measure on upper cuts of the coordinate weights.
Weights are interval lengths, so their total need not be one. -/
structure Law (q : I → ℝ) where
  mass : Finset I → ℝ
  nonneg : ∀ S, 0 ≤ mass S
  marginal : ∀ i, (∑ S, mass S * bit S i) = q i
  upstairs : ∀ S, 0 < mass S → ∀ i j, q i ≤ q j → i ∈ S → j ∈ S

set_option backward.isDefEq.respectTransparency false in
/-- Exact disintegration of the finite coordinate list through nested cuts. -/
theorem exists_law (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) : Nonempty (Law q) := by
  suffices main : ∀ k : ℕ, ∀ p : I → ℝ, (∀ i, 0 ≤ p i) →
      (positives p).card = k → Nonempty (Law p) from main _ q hq rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hp hk
    by_cases hpos : (positives p).Nonempty
    · let M := (positives p).image p
      have hM : M.Nonempty := hpos.image _
      let d := M.min' hM
      have hdM : d ∈ M := Finset.min'_mem M hM
      obtain ⟨i₀, hi₀, hi₀d⟩ := Finset.mem_image.mp hdM
      have hd : 0 < d := hi₀d ▸ (Finset.mem_filter.mp hi₀).2
      have hmin (i : I) (hi : 0 < p i) : d ≤ p i :=
        Finset.min'_le M _
          (Finset.mem_image_of_mem p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      let p' (i : I) := max 0 (p i - d)
      have hp' (i : I) : 0 ≤ p' i := le_max_left _ _
      have hmon {i j : I} (hij : p i ≤ p j) : p' i ≤ p' j :=
        max_le_max le_rfl (sub_le_sub_right hij _)
      have hlt : (positives p').card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro i hi
          have hh : 0 < max 0 (p i - d) := (Finset.mem_filter.mp hi).2
          rw [lt_max_iff] at hh
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by linarith [hh.resolve_left (lt_irrefl _)]⟩
        · intro he
          have hi' : i₀ ∈ positives p' := he.symm ▸ hi₀
          have hh : 0 < p' i₀ := (Finset.mem_filter.mp hi').2
          simp [p', hi₀d] at hh
      obtain ⟨T⟩ := ih (positives p').card hlt p' hp' rfl
      let r := positives p
      let α (S : Finset I) := (if S = r then d else 0) + T.mass S
      refine ⟨{ mass := α, nonneg := ?_, marginal := ?_, upstairs := ?_ }⟩
      · intro S
        unfold α
        apply add_nonneg _ (T.nonneg S)
        split <;> positivity
      · intro i
        have hh : (∑ S : Finset I, (if S = r then d else 0) * bit S i) = d * bit r i := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp only [α, add_mul, Finset.sum_add_distrib, hh, T.marginal, p']
        by_cases hi : 0 < p i
        · have hir : i ∈ r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          rw [bit, ite_eq_left hir, mul_one, max_eq_right (sub_nonneg.mpr (hmin i hi))]
          ring
        · have hir : i ∉ r := fun he => hi (Finset.mem_filter.mp he).2
          rw [bit, ite_eq_right hir, mul_zero, zero_add, max_eq_left (by linarith)]
          linarith only [le_of_not_gt hi, hp i]
      · intro S hS i j hij hi
        by_cases he : S = r
        · subst S
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans_le hij⟩
        · have hT : 0 < T.mass S := by simpa only [α, ite_eq_right he, zero_add] using hS
          exact T.upstairs S hT i j (hmon hij) hi
    · have hp₀ (i : I) : p i = 0 := by
        have hh : ¬ 0 < p i := fun h => hpos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        exact le_antisymm (le_of_not_gt hh) (hp i)
      exact ⟨⟨fun _ => 0, fun _ => le_rfl, fun i => by simp [hp₀], fun _ h => (lt_irrefl _ h).elim⟩⟩

/-- The total measure of the cuts separating a pair is exactly the
difference of the two weights. -/
theorem Law.separation {q : I → ℝ} (T : Law q) (i j : I) :
    (∑ S, T.mass S * |bit S i - bit S j|) = |q i - q j| := by
  wlog h : q i ≤ q j generalizing i j
  · simp_rw [abs_sub_comm (bit _ i) (bit _ j), abs_sub_comm (q i) (q j)]
    exact this j i (le_of_not_ge h)
  rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  calc
    _ = ∑ S, T.mass S * (bit S j - bit S i) := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : T.mass S = 0
      · rw [hS, zero_mul, zero_mul]
      · have hbit : bit S i ≤ bit S j :=
          bit_le S (T.upstairs S (lt_of_le_of_ne (T.nonneg S) (Ne.symm hS)) i j h)
        rw [abs_of_nonpos (sub_nonpos.mpr hbit), neg_sub]
    _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, T.marginal]

/-- The weighted sum of cut sizes is the total coordinate mass. -/
theorem Law.sum_card {q : I → ℝ} (T : Law q) :
    (∑ S, T.mass S * (S.card : ℝ)) = ∑ i, q i := by
  have hcard (S : Finset I) : (S.card : ℝ) = ∑ i, bit S i := by
    have hF : (Finset.univ.filter fun i => i ∈ S) = S := by ext i; simp
    simp only [bit, ← Finset.sum_filter, hF, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => T.marginal i)

end Papers.LowTotalDegree.BCSHalting.BaseSpectralLayer
