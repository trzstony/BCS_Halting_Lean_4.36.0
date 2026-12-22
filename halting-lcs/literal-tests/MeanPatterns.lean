import FiveFamilies

set_option autoImplicit false
open scoped BigOperators

namespace HaltingLCS.LiteralTests

noncomputable section

variable (r : ℕ) (hr : 4 < r) (ΩR Ω1 Ω2 : Type)
variable [Fintype ΩR] [Fintype Ω1] [Fintype Ω2]
variable [Nonempty ΩR] [Nonempty Ω1] [Nonempty Ω2]

def testMean (c : (f : Family) → Seeds r hr ΩR Ω1 Ω2 f → ℝ) : ℝ :=
  ∑ x : Σ f : Family, Seeds r hr ΩR Ω1 Ω2 f,
    (seedWeight r hr ΩR Ω1 Ω2 x : ℝ) * c x.1 x.2

omit [Nonempty ΩR] [Nonempty Ω1] [Nonempty Ω2] in
theorem testMean_eq (c : (f : Family) → Seeds r hr ΩR Ω1 Ω2 f → ℝ) :
    testMean r hr ΩR Ω1 Ω2 c =
      (∑ f : Family, 𝔼 a : Seeds r hr ΩR Ω1 Ω2 f, c f a) / 5 := by
  unfold testMean
  rw [Fintype.sum_sigma, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro f _
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  simp only [seedWeight, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  ring

omit [Nonempty ΩR] [Nonempty Ω1] [Nonempty Ω2] in
/-- A fixed family is visible in the mean without requiring a lower
bound on individual coefficients' sampling probabilities. -/
theorem family_le_mean (c : (f : Family) → Seeds r hr ΩR Ω1 Ω2 f → ℝ)
    (hc : ∀ f a, 0 ≤ c f a) (f : Family) :
    (𝔼 a : Seeds r hr ΩR Ω1 Ω2 f, c f a) ≤ 5 * testMean r hr ΩR Ω1 Ω2 c := by
  rw [testMean_eq]
  have h := Finset.single_le_sum (f := fun f => 𝔼 a : Seeds r hr ΩR Ω1 Ω2 f, c f a)
    (fun f _ => Finset.expect_nonneg fun a _ => hc f a) (Finset.mem_univ f)
  linarith only [h]

/-- For a fixed index pattern, only the number of allowed patterns
enters the estimate; the coefficient law remains averaged. -/
theorem pattern_le_mean {P Q : Type} [Fintype P] [Fintype Q]
    (c : P × Q → ℝ) (hc : ∀ x, 0 ≤ c x) (p : P) :
    (𝔼 q : Q, c (p,q)) ≤ (Fintype.card P : ℝ) * (𝔼 z : P × Q, c z) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rw [Fintype.card_mul_expect]
  exact Finset.single_le_sum (fun p _ => Finset.expect_nonneg fun q _ => hc (p,q))
    (Finset.mem_univ p)

end

end HaltingLCS.LiteralTests
