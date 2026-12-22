import MeanPatterns

set_option autoImplicit false
open scoped BigOperators

/-! Join the root laws to the additive presentations with the exact
half/half law and uniform selection of root pair on the additive side. -/
namespace HaltingLCS.LiteralTests

noncomputable section

variable {L P : Type} [Fintype L] [Fintype P] [Nonempty P]
variable {C : P → Type} [∀ p, Fintype (C p)]

def joinedWeight (μ : L → ℚ) (ν : ∀ p, C p → ℚ) : L ⊕ (Σ p, C p) → ℚ
  | .inl a => μ a / 2
  | .inr ⟨p,a⟩ => ν p a / (2 * Fintype.card P)

omit [Fintype L] [∀ p, Fintype (C p)] in
theorem joinedWeight_pos (μ : L → ℚ) (ν : ∀ p, C p → ℚ)
    (hμ : ∀ a, 0 < μ a) (hν : ∀ p a, 0 < ν p a) (a : L ⊕ (Σ p, C p)) :
    0 < joinedWeight μ ν a := by
  rcases a with a | ⟨p, a⟩
  · exact div_pos (hμ a) (by norm_num)
  · exact div_pos (hν p a) (by positivity)

omit [Nonempty P] in
theorem joined_mean_eq (μ : L → ℚ) (ν : ∀ p, C p → ℚ) (cost : L ⊕ (Σ p, C p) → ℝ) :
    ∑ a, (joinedWeight μ ν a : ℝ) * cost a =
      (∑ a, (μ a : ℝ) * cost (.inl a)) / 2 +
      (∑ p, ∑ a, (ν p a : ℝ) * cost (.inr ⟨p,a⟩)) / (2 * Fintype.card P) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_div, Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    simp only [joinedWeight, Rat.cast_div, Rat.cast_ofNat]
    ring
  · apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    simp only [joinedWeight, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    ring

theorem joinedWeight_normalized (μ : L → ℚ) (ν : ∀ p, C p → ℚ)
    (hμ : ∑ a, μ a = 1) (hν : ∀ p, ∑ a, ν p a = 1) :
    ∑ a, joinedWeight μ ν a = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [joinedWeight, ← Finset.sum_div, hμ, hν, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hn : (Fintype.card P : ℚ) ≠ 0 := by positivity
  field_simp
  norm_num

theorem additive_pair_le_joined (μ : L → ℚ) (ν : ∀ p, C p → ℚ)
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ p a, 0 ≤ ν p a)
    (cost : L ⊕ (Σ p, C p) → ℝ) (hc : ∀ x, 0 ≤ cost x) (p : P) :
    (∑ a, (ν p a : ℝ) * cost (.inr ⟨p,a⟩)) ≤
      (2 * Fintype.card P : ℝ) * ∑ a, (joinedWeight μ ν a : ℝ) * cost a := by
  rw [joined_mean_eq]
  have h := Finset.single_le_sum (f := fun p => ∑ a, (ν p a : ℝ) * cost (.inr ⟨p,a⟩))
    (fun p _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (by exact_mod_cast hν p a) (hc _)) (Finset.mem_univ p)
  have hg : 0 ≤ (∑ a, (μ a : ℝ) * cost (.inl a)) / 2 :=
    div_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (by exact_mod_cast hμ a) (hc _)) (by norm_num)
  have hd : 0 < (2 * Fintype.card P : ℝ) := by positivity
  rw [mul_add, mul_div_cancel₀ _ hd.ne']
  linarith only [h, mul_nonneg hd.le hg]

end

end HaltingLCS.LiteralTests
