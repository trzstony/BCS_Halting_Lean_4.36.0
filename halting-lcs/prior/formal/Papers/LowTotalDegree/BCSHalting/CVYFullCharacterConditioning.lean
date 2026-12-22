module

public import Papers.LowTotalDegree.BCSHalting.TraceCharacter
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-! Conditional signs for binary-vector characters, including a deterministic
choice with at least the weighted score. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullCharacterConditioning

open Finset TraceCharacter

variable {F G : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] [Fintype G]

def signChoice (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem signChoice_mul (x : ℝ) : signChoice x * x = |x| := by
  by_cases hx : 0 ≤ x
  · rw [signChoice, ite_eq_left hx, one_mul, abs_of_nonneg hx]
  · rw [signChoice, ite_eq_right hx, neg_one_mul, abs_of_neg (lt_of_not_ge hx)]

theorem signChoice_cases (x : ℝ) : signChoice x = 1 ∨ signChoice x = -1 := by
  unfold signChoice
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Fintype F] [CharP F 2] in
theorem sign_cases (a b : F) : sign a b = 1 ∨ sign a b = -1 := by
  unfold sign bitSign
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [CharP F 2] in
def conditionalMass (a : F) (x : ℝ) (b : F) : ℝ :=
  (1 + signChoice x * sign a b) / Fintype.card F

omit [CharP F 2] in
theorem conditionalMass_nonneg (a : F) (x : ℝ) (b : F) : 0 ≤ conditionalMass a x b := by
  unfold conditionalMass
  apply div_nonneg _ (by positivity)
  rcases signChoice_cases x with hx | hx <;> rcases sign_cases a b with hb | hb <;>
    norm_num [hx, hb]

omit [CharP F 2] in
theorem conditionalMass_total {a : F} (ha : a ≠ 0) (x : ℝ) :
    ∑ b, conditionalMass a x b = 1 := by
  classical
  simp only [conditionalMass, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sign, ite_eq_right ha, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  exact div_self (by positivity)

theorem conditionalMass_sign [DecidableEq F] (a b : F) (hb : b ≠ 0) (x : ℝ) :
    (∑ c, conditionalMass a x c * sign b c) = if a = b then signChoice x else 0 := by
  classical
  have hSum : (∑ c, conditionalMass a x c * sign b c) =
      ((∑ c, sign b c) + signChoice x * ∑ c, sign a c * sign b c) / Fintype.card F := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold conditionalMass
    ring
  simp only [hSum, sum_sign, ite_eq_right hb, sum_sign_mul, CharTwo.add_eq_zero, zero_add]
  by_cases he : a = b
  · rw [ite_eq_left he, ite_eq_left he, mul_div_cancel_right₀ _ (by positivity)]
  · rw [ite_eq_right he, ite_eq_right he, mul_zero, zero_div]

private theorem exists_ge_average {C : Type} [Fintype C] (μ f : C → ℝ) (hμ : ∀ c, 0 ≤ μ c)
    (hT : ∑ c, μ c = 1) : ∃ c, 0 < μ c ∧ (∑ a, μ a * f a) ≤ f c := by
  classical
  by_contra! hn
  let A := ∑ c, μ c * f c
  have he : ∃ c, 0 < μ c := by
    by_contra! hh
    have hh' : (∑ c, μ c) ≤ 0 := Finset.sum_nonpos fun c _ => hh c
    rw [hT] at hh'
    linarith
  have hw (c : C) : μ c * f c ≤ μ c * A := by
    by_cases hp : 0 < μ c
    · exact (mul_lt_mul_of_pos_left (hn c hp) hp).le
    · have hz := le_antisymm (not_lt.mp hp) (hμ c)
      rw [hz, zero_mul, zero_mul]
  obtain ⟨c, hc⟩ := he
  have hs := Finset.sum_lt_sum (fun c _ => hw c)
    ⟨c, Finset.mem_univ c, mul_lt_mul_of_pos_left (hn c hc) hc⟩
  rw [← Finset.sum_mul, hT, one_mul] at hs
  exact lt_irrefl _ hs

omit [Fintype F] in
/-- Choose a character for a single eigenvector. Its sum of generator scores
is at least the absolute diagonal coefficient at the anchored generator. -/
theorem exists_character_score [Finite F] (gen : G ↪ F) (hgen : ∀ s, gen s ≠ 0)
    (s₀ : G) (d : G → ℝ) :
    ∃ b : F, |d s₀| ≤ ∑ s, d s * sign (gen s) b := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let μ := conditionalMass (gen s₀) (d s₀)
  let f (b : F) := ∑ s, d s * sign (gen s) b
  have hAvg : (∑ b, μ b * f b) = |d s₀| := by
    simp only [f, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hTerm (s : G) : (∑ b, μ b * (d s * sign (gen s) b)) =
        d s * (if s₀ = s then signChoice (d s₀) else 0) := by
      have hCond := conditionalMass_sign (gen s₀) (gen s) (hgen s) (d s₀)
      rw [gen.injective.eq_iff] at hCond
      rw [← hCond, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [hTerm, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [mul_comm, signChoice_mul]
  obtain ⟨b, -, hb⟩ := exists_ge_average μ f (conditionalMass_nonneg _ _)
    (conditionalMass_total (hgen s₀) _)
  rw [hAvg] at hb
  exact ⟨b, hb⟩

end Papers.LowTotalDegree.BCSHalting.CVYFullCharacterConditioning
