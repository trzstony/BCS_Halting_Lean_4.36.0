module

public import Papers.LowTotalDegree.BCSHalting.ComparisonMaskOperators

/-! The joint row law and the positional key used in conditional expectation. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonRowSampling

open Matrix Finset QuantumParallelRepetition
open scoped BigOperators

variable {F X Y : Type} [Field F] [Fintype F] [Fintype X] [Fintype Y]
variable {b k : ℕ}

/-- One sampled question pair and its two independent masks. -/
abbrev Row (X Y F : Type) (b k : ℕ) :=
  (X × Y) × ((Fin b → F) × (Fin k → F))

/-- The unshifted, shifted, and right names are tagged by position. -/
abbrev Key (X Y F : Type) (b k : ℕ) :=
  (X × (Fin b → F)) ⊕ ((X × (Fin b → F)) ⊕ (Y × (Fin k → F)))

def name (L : X → Y → Matrix (Fin k) (Fin b) F)
    (row : Row X Y F b k) (i : Fin 3) : Key X Y F b k :=
  let ((x, y), h, s) := row
  if i = 0 then .inl (x, h)
  else if i = 1 then .inr (.inl (x, h + (L x y).transpose.mulVec s))
  else .inr (.inr (y, s))

/-- Include the random position, drawn independently and uniformly. -/
noncomputable def weight (p : X → Y → ℝ)
    (sample : Fin 3 × Row X Y F b k) : ℝ :=
  p sample.2.1.1 sample.2.1.2 *
    (Fintype.card (Fin b → F) : ℝ)⁻¹ *
    (Fintype.card (Fin k → F) : ℝ)⁻¹ / 3

omit [Field F] [Fintype X] [Fintype Y] in
theorem weight_nonneg (p : X → Y → ℝ) (hp : ∀ x y, 0 ≤ p x y)
    (sample : Fin 3 × Row X Y F b k) : 0 ≤ weight p sample := by
  unfold weight
  exact div_nonneg (mul_nonneg (mul_nonneg (hp _ _) (by positivity)) (by positivity))
    (by norm_num)

omit [Field F] in
/-- Exact sampling identity, including the position's 1/3 weight. -/
theorem sum_weight (p : X → Y → ℝ) (f : Fin 3 × Row X Y F b k → ℝ) :
    ∑ a, weight p a * f a =
      (1 / 3 : ℝ) * ∑ i : Fin 3, ∑ x, ∑ y, p x y *
        ((Fintype.card (Fin k → F) : ℝ)⁻¹ * ∑ s,
          ((Fintype.card (Fin b → F) : ℝ)⁻¹ * ∑ h, f (i, (x, y), h, s))) := by
  simp only [weight, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem weight_normalized (p : X → Y → ℝ) (hp : (∑ x, ∑ y, p x y) = 1) :
    ∑ a : Fin 3 × Row X Y F b k, weight p a = 1 := by
  rw [show (∑ a : Fin 3 × Row X Y F b k, weight p a) =
      ∑ a : Fin 3 × Row X Y F b k, weight p a * (1 : ℝ) by simp, sum_weight]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hb : (Fintype.card (Fin b → F) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hk : (Fintype.card (Fin k → F) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [inv_mul_cancel₀ hb, mul_one, inv_mul_cancel₀ hk, hp,
    Fintype.card_fin]
  norm_num

end Papers.LowTotalDegree.BCSHalting.ComparisonRowSampling
