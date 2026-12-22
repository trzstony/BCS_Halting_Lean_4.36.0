module

public import Papers.LowTotalDegree.BCSHalting.ComparisonRowSampling
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod

/-! Truncating a uniform mask on a padded answer space gives exactly
the uniform law on the original answer space, including width zero. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.UniformMaskPrefix

open scoped BigOperators

def restrict {F : Type} {m b : ℕ} (h : m ≤ b) (a : Fin b → F) : Fin m → F :=
  fun i => a (Fin.castLE h i)

theorem uniform_restrict {F : Type} [Fintype F] [Nonempty F]
    {m b : ℕ} (h : m ≤ b) (f : (Fin m → F) → ℝ) :
    (Fintype.card (Fin b → F) : ℝ)⁻¹ * (∑ a, f (restrict h a)) =
      (Fintype.card (Fin m → F) : ℝ)⁻¹ * ∑ a, f a := by
  let e₀ : Fin m ⊕ Fin (b - m) ≃ Fin b :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  let e : (Fin b → F) ≃ (Fin m → F) × (Fin (b - m) → F) :=
    (Equiv.arrowCongr e₀.symm (Equiv.refl F)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have he (a : Fin b → F) : (e a).1 = restrict h a := by
    rfl
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod] at hcard
  have hsum : (∑ a, f (restrict h a)) = ∑ p : (Fin m → F) × (Fin (b - m) → F), f p.1 :=
    Fintype.sum_equiv e _ _ fun a => (congrArg f (he a)).symm
  rw [hsum, hcard, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hm : (Fintype.card (Fin m → F) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn : (Fintype.card (Fin (b - m) → F) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

end Papers.LowTotalDegree.BCSHalting.UniformMaskPrefix
