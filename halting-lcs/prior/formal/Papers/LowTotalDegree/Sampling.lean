module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Exact sampling from blocks (Lemma `lem:pair`, revised)

Source: revised `label-free-final.tex`, Appendix B, and revised `tensor-stability.tex`,
Appendix "Exact sampling from blocks" (identical text).

Let `𝒳` have `n ≥ 2` elements. A block `S ⊆ 𝒳` is drawn from a law `μ` supported on `|S| ≥ 2`
(sizes may vary), then an ordered pair `(x, y)` uniformly among the distinct pairs of `S`. The
hypothesis is that `Pr[x = a, y = b] = 1/(n(n-1))` for `a ≠ b`. Independently, `z = x` with
probability `1/n` and `z = y` otherwise.

## Main results

* `IsPairLaw.marginal_eq` — `Pr[x = a] = 1/n` follows by summing the distinct-pair law.
* `IsPairLaw.sampleProb_eq` — `x, z` are independent and uniform on `𝒳`.
* `sum_condZ_eq` — conditional on `S`, `z` is uniform on `S` (and `x` is by construction).
* `agreement_prob_eq`, `agreement_prob_le` — conditional on `S, x`, two words disagreeing at `x`
  agree at `z` with probability exactly `(1 - 1/n) a_S / (|S| - 1)`, hence at most
  `(1 - 1/n) χ` when `a_S ≤ χ (|S| - 1)`.
* `IsPairLaw.global_agreement_le` — distinct global words agree on at most a `(1 - 1/n) χ`
  fraction of `𝒳`, i.e. global relative distance at least `1 - (1 - 1/n) χ`.
-/

@[expose] public section

namespace Papers.LowTotalDegree

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `Pr[x = a, y = b]` when `S ∼ μ` and `(x, y)` is a uniform ordered pair of distinct points of
`S`. -/
noncomputable def pairProb (μ : Finset X → ℝ) (a b : X) : ℝ :=
  ∑ S : Finset X, μ S * (if a ∈ S ∧ b ∈ S then (1 : ℝ) else 0) /
    ((S.card : ℝ) * ((S.card : ℝ) - 1))

lemma pairProb_def (μ : Finset X → ℝ) (a b : X) : pairProb μ a b =
    ∑ S : Finset X, μ S * (if a ∈ S ∧ b ∈ S then (1 : ℝ) else 0) /
      ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
  unfold pairProb; rfl

/-- Hypotheses of Lemma `lem:pair`: `n ≥ 2`, `μ` is a probability law on blocks of size at least
two, and the induced distinct-pair law is uniform over the distinct ordered pairs of `𝒳`. -/
structure IsPairLaw (μ : Finset X → ℝ) : Prop where
  two_le_card : 2 ≤ Fintype.card X
  nonneg : ∀ S, 0 ≤ μ S
  sum_eq_one : ∑ S, μ S = 1
  two_le_of_ne_zero : ∀ S, μ S ≠ 0 → 2 ≤ S.card
  pair_uniform : ∀ a b : X, a ≠ b →
    pairProb μ a b = 1 / ((Fintype.card X : ℝ) * ((Fintype.card X : ℝ) - 1))

/-- Conditional law of `z` given `S` and `x`: `z = x` with probability `1/n`, otherwise `z = y`
with `y` uniform on `S \ {x}`. -/
noncomputable def condZ (n : ℕ) (S : Finset X) (x z : X) : ℝ :=
  (if z = x then (1 : ℝ) else 0) / n +
    (1 - 1 / (n : ℝ)) * ((if z ∈ S ∧ z ≠ x then (1 : ℝ) else 0) / ((S.card : ℝ) - 1))

/-- Joint law of `(x, z)`. -/
noncomputable def sampleProb (μ : Finset X → ℝ) (x z : X) : ℝ :=
  ∑ S : Finset X, μ S * ((if x ∈ S then (1 : ℝ) else 0) / S.card) *
    condZ (Fintype.card X) S x z

omit [Fintype X] [DecidableEq X] in
lemma card_sub_one_pos_of_two_le {S : Finset X} (h : 2 ≤ S.card) :
    (0 : ℝ) < (S.card : ℝ) - 1 := by
  have : (2 : ℝ) ≤ S.card := by exact_mod_cast h
  linarith

/-- Counting `S \ {x}` inside the ambient sum. -/
lemma sum_erase_indicator {S : Finset X} {x : X} (hx : x ∈ S) (hS : 1 ≤ S.card) :
    ∑ z ∈ univ.erase x, (if x ∈ S ∧ z ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) - 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (univ.erase x).filter (fun z => x ∈ S ∧ z ∈ S) = S.erase x := by
    ext z; simp [hx, and_comm]
  rw [this, Finset.card_erase_of_mem hx, Nat.cast_sub hS]
  simp

namespace IsPairLaw

variable {μ : Finset X → ℝ}

lemma card_sub_one_pos (h : IsPairLaw μ) : (0 : ℝ) < (Fintype.card X : ℝ) - 1 := by
  have : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast h.two_le_card
  linarith

/-- **`Pr[x = a] = 1/n`**, obtained by summing the distinct-pair law over `b ≠ a`. -/
theorem marginal_eq (h : IsPairLaw μ) (x : X) :
    ∑ S : Finset X, μ S * ((if x ∈ S then (1 : ℝ) else 0) / S.card) = 1 / Fintype.card X := by
  have hn1 := h.card_sub_one_pos
  set n : ℝ := (Fintype.card X : ℝ) with hn
  have hsum : ∑ z ∈ univ.erase x, pairProb μ x z = 1 / n := by
    rw [Finset.sum_congr rfl fun z hz => h.pair_uniform x z (Finset.ne_of_mem_erase hz).symm]
    rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ x), card_univ, nsmul_eq_mul]
    have : ((Fintype.card X - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub (by have := h.two_le_card; omega)]; simp [hn]
    rw [this, ← hn]
    field_simp
  rw [← hsum]
  unfold pairProb
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hμ : μ S = 0
  · simp [hμ]
  have hS2 := h.two_le_of_ne_zero S hμ
  have hS1 := card_sub_one_pos_of_two_le hS2
  simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
  congr 1
  by_cases hx : x ∈ S
  · rw [sum_erase_indicator hx (by omega)]; simp only [hx, ite_true]
    field_simp
  · simp [hx]

/-- **Lemma `lem:pair`.** `x, z` are independent and uniform on `𝒳`: every ordered pair has
probability `1/n²`. -/
theorem sampleProb_eq (h : IsPairLaw μ) (x z : X) :
    sampleProb μ x z = 1 / (Fintype.card X : ℝ) ^ 2 := by
  have hn1 := h.card_sub_one_pos
  have hn0 : (0 : ℝ) < Fintype.card X := by linarith
  unfold sampleProb condZ
  by_cases hzx : z = x
  · subst hzx
    simp only [ite_true, ne_eq, not_true_eq_false, and_false, ite_false, zero_div,
      mul_zero, add_zero]
    rw [← Finset.sum_mul, h.marginal_eq z]
    field_simp
  · simp only [hzx, ite_false, zero_div, zero_add, ne_eq, not_false_eq_true, and_true]
    have hpair := h.pair_uniform x z (Ne.symm hzx)
    unfold pairProb at hpair
    have key : ∀ S : Finset X,
        μ S * ((if x ∈ S then (1 : ℝ) else 0) / S.card) *
          ((1 - 1 / (Fintype.card X : ℝ)) *
            ((if z ∈ S then (1 : ℝ) else 0) / ((S.card : ℝ) - 1)))
        = (1 - 1 / (Fintype.card X : ℝ)) *
          (μ S * (if x ∈ S ∧ z ∈ S then (1 : ℝ) else 0) /
            ((S.card : ℝ) * ((S.card : ℝ) - 1))) := by
      intro S
      by_cases hx : x ∈ S <;> by_cases hz : z ∈ S <;> simp [hx, hz]
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [Finset.sum_congr rfl fun S _ => key S, ← Finset.mul_sum, hpair]
    field_simp

end IsPairLaw

omit [Fintype X] in
/-- **Lemma `lem:pair`, conditional marginal.** Given a block `S` with `|S| ≥ 2`, the point `z`
is uniform on `S` (the point `x` is uniform on `S` by construction). -/
theorem sum_condZ_eq {n : ℕ} (hn : 0 < n) {S : Finset X} (hS : 2 ≤ S.card) {z : X}
    (hz : z ∈ S) : ∑ x ∈ S, (1 / (S.card : ℝ)) * condZ n S x z = 1 / S.card := by
  have hb1 := card_sub_one_pos_of_two_le hS
  have hb0 : (0 : ℝ) < S.card := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcount : ∑ x ∈ S, (if z ∈ S ∧ z ≠ x then (1 : ℝ) else 0) = (S.card : ℝ) - 1 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : S.filter (fun x => z ∈ S ∧ z ≠ x) = S.erase z := by
      ext x; simp [hz, eq_comm, and_comm]
    rw [this, Finset.card_erase_of_mem hz, Nat.cast_sub (by omega)]
    simp
  unfold condZ
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq S z,
    ← Finset.mul_sum, ← Finset.sum_div, hcount]
  simp only [hz, ite_true]
  field_simp
  ring

omit [Fintype X] in
/-- **Agreement at the second point (exact form).** If two words `g, h` disagree at `x`, then
conditional on `S, x` the probability that they agree at `z` is `(1 - 1/n) a_S / (|S| - 1)`, where
`a_S` counts their agreements in `S`. -/
theorem agreement_prob_eq [Fintype X] {Γ : Type*} [DecidableEq Γ] (n : ℕ) (S : Finset X)
    {g h : X → Γ} {x : X} (hxg : g x ≠ h x) :
    ∑ z : X, condZ n S x z * (if g z = h z then (1 : ℝ) else 0) =
      (1 - 1 / (n : ℝ)) * ((S.filter fun z => g z = h z).card / ((S.card : ℝ) - 1)) := by
  have hterm : ∀ z : X, condZ n S x z * (if g z = h z then (1 : ℝ) else 0) =
      (1 - 1 / (n : ℝ)) / ((S.card : ℝ) - 1) *
        (if z ∈ S ∧ g z = h z then (1 : ℝ) else 0) := by
    intro z
    unfold condZ
    by_cases hzx : z = x
    · subst hzx; simp [hxg]
    · by_cases hzS : z ∈ S <;> by_cases hgz : g z = h z <;> simp [hzx, hzS, hgz]
      ring
  rw [Finset.sum_congr rfl fun z _ => hterm z, ← Finset.mul_sum, Finset.sum_boole]
  have : (univ.filter fun z => z ∈ S ∧ g z = h z) = S.filter fun z => g z = h z := by
    ext z; simp
  rw [this]
  ring

/-- **Agreement at the second point.** If moreover `a_S ≤ χ (|S| - 1)` and `|S| ≥ 2`, the
conditional agreement probability is at most `(1 - 1/n) χ` (any real `χ`). -/
theorem agreement_prob_le {Γ : Type*} [DecidableEq Γ] {n : ℕ} (hn : 0 < n) {S : Finset X}
    (hS : 2 ≤ S.card) {g h : X → Γ} {x : X} (hxg : g x ≠ h x) {χ : ℝ}
    (hagree : ((S.filter fun z => g z = h z).card : ℝ) ≤ χ * ((S.card : ℝ) - 1)) :
    ∑ z : X, condZ n S x z * (if g z = h z then (1 : ℝ) else 0) ≤ (1 - 1 / (n : ℝ)) * χ := by
  rw [agreement_prob_eq n S hxg]
  have hb1 := card_sub_one_pos_of_two_le hS
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hn
    linarith
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hb1).mpr hagree) hfac0

namespace IsPairLaw

variable {μ : Finset X → ℝ}

/-- **Global distance.** Suppose that on every supported block the restrictions of two global
words `P, Q` that differ somewhere on the block agree on at most `χ (|S| - 1)` coordinates. If
`P ≠ Q` then they agree on at most a `(1 - 1/n) χ` fraction of `𝒳`; that is, the global relative
distance is at least `1 - (1 - 1/n) χ`. -/
theorem global_agreement_le (h : IsPairLaw μ) {Γ : Type*} [DecidableEq Γ] {P Q : X → Γ}
    (hPQ : P ≠ Q) {χ : ℝ}
    (hlocal : ∀ S, μ S ≠ 0 → (∃ y ∈ S, P y ≠ Q y) →
      ((S.filter fun z => P z = Q z).card : ℝ) ≤ χ * ((S.card : ℝ) - 1)) :
    ((univ.filter fun z => P z = Q z).card : ℝ) / Fintype.card X ≤
      (1 - 1 / (Fintype.card X : ℝ)) * χ := by
  obtain ⟨x, hx⟩ : ∃ x, P x ≠ Q x := by
    by_contra hall; push Not at hall; exact hPQ (funext hall)
  have hn0 : (0 : ℝ) < Fintype.card X := by
    have := h.card_sub_one_pos; linarith
  have hnN : 0 < Fintype.card X := by exact_mod_cast hn0
  set κ : ℝ := (1 - 1 / (Fintype.card X : ℝ)) * χ with hκ
  have hjoint : ∑ z : X, sampleProb μ x z * (if P z = Q z then (1 : ℝ) else 0) =
      ((univ.filter fun z => P z = Q z).card : ℝ) / (Fintype.card X : ℝ) ^ 2 := by
    simp_rw [h.sampleProb_eq x, ← Finset.mul_sum, Finset.sum_boole]
    field_simp
  have hexp : ∑ z : X, sampleProb μ x z * (if P z = Q z then (1 : ℝ) else 0) =
      ∑ S : Finset X, μ S * ((if x ∈ S then (1 : ℝ) else 0) / S.card) *
        ∑ z : X, condZ (Fintype.card X) S x z * (if P z = Q z then (1 : ℝ) else 0) := by
    unfold sampleProb
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun z _ => by ring
  have hbound : ∑ S : Finset X, μ S * ((if x ∈ S then (1 : ℝ) else 0) / S.card) *
        ∑ z : X, condZ (Fintype.card X) S x z * (if P z = Q z then (1 : ℝ) else 0) ≤
      ∑ S : Finset X, μ S * ((if x ∈ S then (1 : ℝ) else 0) / S.card) * κ := by
    refine Finset.sum_le_sum fun S _ => ?_
    have hw : 0 ≤ μ S * ((if x ∈ S then (1 : ℝ) else 0) / S.card) := by
      have := h.nonneg S; positivity
    by_cases hμ : μ S = 0
    · simp [hμ]
    by_cases hxS : x ∈ S
    · exact mul_le_mul_of_nonneg_left
        (agreement_prob_le hnN (h.two_le_of_ne_zero S hμ) hx (hlocal S hμ ⟨x, hxS, hx⟩)) hw
    · simp [hxS]
  rw [← Finset.sum_mul, h.marginal_eq x, ← hexp, hjoint] at hbound
  rw [div_le_iff₀ hn0]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Fintype.card X : ℝ) ^ 2)] at hbound
  calc ((univ.filter fun z => P z = Q z).card : ℝ)
      ≤ 1 / (Fintype.card X : ℝ) * κ * (Fintype.card X : ℝ) ^ 2 := hbound
    _ = κ * Fintype.card X := by field_simp

end IsPairLaw

end Papers.LowTotalDegree
