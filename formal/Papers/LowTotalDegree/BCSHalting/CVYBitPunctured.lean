module

public import Papers.LowTotalDegree.BCSHalting.CVYBitComplexity
public import Papers.LowTotalDegree.BCSHalting.RecoveryDistance
import Mathlib.Tactic

/-! Punctured polynomial identification on the original density.
The same argument handles the inner hidden probe and the pointed outer line. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder

/-- Real indicator with one fixed, classical decidability instance. -/
noncomputable def bitIndicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- Two bounded-degree polynomials either agree identically or disagree
at a uniform nonzero point with probability at least one half. -/
theorem punctured_disagreement (hq : 2 * d + 1 ≤ Fintype.card F) (p r : Polynomial F)
    (hp : p.natDegree ≤ d) (hr : r.natDegree ≤ d) (hne : p ≠ r) :
    (1 : ℝ) ≤ 2 * (𝔼 u : NonzeroParameter F, bitIndicator (p.eval u.val ≠ r.eval u.val)) := by
  classical
  let agrees (u : NonzeroParameter F) := p.eval u.val = r.eval u.val
  have hagree : (univ.filter agrees).card ≤ d := by
    refine (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans
      (card_agree_le hp hr hne)
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
  have hcomp := card_filter_add_card_filter_not (s := (univ : Finset (NonzeroParameter F))) agrees
  rw [card_univ, bitPunctured_card] at hcomp
  have hn : Fintype.card (NonzeroParameter F) ≤ 2 * (univ.filter fun u => ¬agrees u).card := by
    rw [bitPunctured_card]
    omega
  have hpos : (0 : ℝ) < Fintype.card (NonzeroParameter F) := by
    exact_mod_cast (show 0 < Fintype.card (NonzeroParameter F) from Fintype.card_pos)
  change (1 : ℝ) ≤ 2 * (𝔼 u : NonzeroParameter F, bitIndicator (¬agrees u))
  have hs : (∑ u : NonzeroParameter F, bitIndicator (¬agrees u)) =
      ((univ.filter fun u => ¬agrees u).card : ℝ) := by
    calc
      _ = ∑ u : NonzeroParameter F, if ¬agrees u then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro u _
        by_cases hh : agrees u <;> simp [bitIndicator, hh]
      _ = _ := by
        rw [← sum_filter]
        simp only [sum_const, nsmul_eq_mul, mul_one]
  rw [Fintype.expect_eq_sum_div_card, hs, ← mul_div_assoc, le_div_iff₀ hpos, one_mul]
  exact_mod_cast hn

variable {ι κ A B T : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B] [Fintype T]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- The average over a parameter independent of the two questions can be
taken inside the original-state outcome distribution. -/
theorem expect_prob_swap (ρ : Density) (M : POVM A ι) (N : POVM B κ)
    (bad : T → A → B → Prop) :
    (𝔼 t : T, MixedBlock.prob ρ M N (bad t)) =
      ∑ a, ∑ b, ((M.effect a ⊗ₖ N.effect b) * ρ).trace.re *
        (𝔼 t : T, bitIndicator (bad t a b)) := by
  classical
  simp only [Fintype.expect_eq_sum_div_card, MixedBlock.prob]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset T)) (t := (univ : Finset B))]
  simp only [sum_div]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases h : bad t a b <;> simp [bitIndicator, h, div_eq_mul_inv]

/-- Whole-polynomial disagreement is at most twice the average disagreement
on nonzero parameters, for POVMs that do not depend on the parameter. -/
theorem prob_poly_ne_le_punctured {ρ : Density} (hρ : ρ.PosSemidef)
    (M : POVM A ι) (N : POVM B κ) (hq : 2 * d + 1 ≤ Fintype.card F)
    (p : A → Polynomial F) (r : B → Polynomial F)
    (hp : ∀ a, (p a).natDegree ≤ d) (hr : ∀ b, (r b).natDegree ≤ d) :
    MixedBlock.prob ρ M N (fun a b => p a ≠ r b) ≤
      2 * (𝔼 u : NonzeroParameter F,
        MixedBlock.prob ρ M N (fun a b => (p a).eval u.val ≠ (r b).eval u.val)) := by
  classical
  rw [expect_prob_swap]
  unfold MixedBlock.prob
  simp only [mul_sum]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  let w := ((M.effect a ⊗ₖ N.effect b) * ρ).trace.re
  have hw : 0 ≤ w := RecoveryDistance.pair_mass_nonneg hρ M N a b
  have he (u : NonzeroParameter F) :
      0 ≤ bitIndicator ((p a).eval u.val ≠ (r b).eval u.val) := by
    unfold bitIndicator
    split <;> positivity
  by_cases hn : p a = r b
  · rw [ite_eq_right (not_not_intro hn)]
    exact mul_nonneg (by norm_num) (mul_nonneg hw (expect_nonneg fun u _ => he u))
  · rw [ite_eq_left hn]
    have hd := punctured_disagreement hq _ _ (hp a) (hr b) hn
    calc
      w = w * 1 := (mul_one _).symm
      _ ≤ w * (2 * (𝔼 u : NonzeroParameter F,
          bitIndicator ((p a).eval u.val ≠ (r b).eval u.val))) := mul_le_mul_of_nonneg_left hd hw
      _ = _ := by ring

end Papers.LowTotalDegree.BCSHalting.CVY
