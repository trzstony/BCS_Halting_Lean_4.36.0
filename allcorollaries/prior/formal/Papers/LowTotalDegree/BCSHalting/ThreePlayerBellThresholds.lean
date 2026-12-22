module

public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORNormalize
import Mathlib.Tactic

/-! Exact thresholds in main.tex, Corollary "Approximation thresholds".
No supremum of entangled values is assumed to be attained. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreePlayerBellThresholds

open Finset ThreePlayerXORNormalize

variable {T Q : Type} [Fintype T] [Fintype Q] [DecidableEq Q]

/-- A coalesced XOR game gives the manuscript's signed Bell functional with
exactly unit l₁ norm. -/
theorem folded_bell_l1 (fold : T → Q) (w σ : T → ℝ)
    (hZ : 0 < totalAbs fold w σ) :
    ∑ q, |foldedWeight fold w σ q * foldedSign fold w σ q| = 1 := by
  calc
    _ = ∑ q, foldedWeight fold w σ q := by
      refine sum_congr rfl fun q _ => ?_
      unfold foldedSign
      split_ifs <;> simp [abs_of_nonneg (foldedWeight_nonneg fold w σ q)]
    _ = 1 := foldedWeight_normalized fold w σ hZ

/-- Changing one player's global sign negates every expected product. On a
negation-closed set of attainable biases, allowing the magnitude therefore
does not change the supremum. -/
theorem abs_sSup_eq (S : Set ℝ) (hne : S.Nonempty) (hb : BddAbove S)
    (hflip : ∀ x ∈ S, -x ∈ S) : sSup (abs '' S) = sSup S := by
  have ha (x : ℝ) (h : x ∈ S) : |x| ∈ S := by
    by_cases hx : 0 ≤ x
    · simpa only [abs_of_nonneg hx] using h
    · simpa only [abs_of_neg (lt_of_not_ge hx)] using hflip x h
  have hsub : abs '' S ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact ha x hx
  apply le_antisymm
  · exact csSup_le (hne.image _) fun _ h => le_csSup hb (hsub h)
  · apply csSup_le hne
    intro x hx
    exact (le_abs_self x).trans (le_csSup (hb.mono hsub) ⟨x, hx, rfl⟩)

/-- Winning probabilities for XOR are affine in bias, even for a game value
defined as a supremum over finite-dimensional strategies. -/
theorem xor_sup_win_eq (S : Set ℝ) (hne : S.Nonempty) (hb : BddAbove S) :
    sSup ((fun b : ℝ => (1 + b) / 2) '' S) = (1 + sSup S) / 2 := by
  have hupper : BddAbove ((fun b : ℝ => (1 + b) / 2) '' S) := by
    refine ⟨(1 + sSup S) / 2, ?_⟩
    rintro _ ⟨b, hb', rfl⟩
    linarith [le_csSup hb hb']
  apply le_antisymm
  · apply csSup_le (hne.image _)
    rintro _ ⟨b, hb', rfl⟩
    linarith [le_csSup hb hb']
  · let v := sSup ((fun b : ℝ => (1 + b) / 2) '' S)
    have hu : sSup S ≤ 2 * v - 1 := by
      apply csSup_le hne
      intro b h
      have hle := le_csSup hupper (show (1 + b) / 2 ∈ (fun t : ℝ => (1 + t) / 2) '' S from
        ⟨b, h, rfl⟩)
      change (1 + b) / 2 ≤ v at hle
      linarith
    change (1 + sSup S) / 2 ≤ v
    linarith

/-- Bell absolute value from the corresponding XOR quantum value. -/
theorem bell_value_eq_twice_win_sub_one (S : Set ℝ) (hne : S.Nonempty) (hb : BddAbove S)
    (hflip : ∀ x ∈ S, -x ∈ S) :
    sSup (abs '' S) = 2 * sSup ((fun b : ℝ => (1 + b) / 2) '' S) - 1 := by
  rw [abs_sSup_eq S hne hb hflip, xor_sup_win_eq S hne hb]
  ring

/-- Strict separation for any additive XOR accuracy below 1/4. -/
theorem xor_additive_separation (d : ℝ) (hd : 0 ≤ d) (hd' : d < 1 / 4) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ 2 * ε + η < 1 ∧
      (1 + η) / 2 + d < 1 - ε - d := by
  let a := 1 / 2 - 2 * d
  refine ⟨a / 4, a / 2, ?_, ?_, ?_, ?_⟩ <;> dsimp [a] <;> linarith

/-- Strict separation for the manuscript's one-sided XOR approximation
interval [ω/r, ω] at each r<2. -/
theorem xor_multiplicative_separation (r : ℝ) (hr : 1 ≤ r) (hr' : r < 2) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ 2 * ε + η < 1 ∧
      (1 + η) / 2 < (1 - ε) / r := by
  let a := 2 - r
  have hpos : 0 < a := by dsimp [a]; linarith
  refine ⟨a / 8, a / 4, by positivity, by positivity, ?_, ?_⟩
  · dsimp [a]
    linarith
  · rw [lt_div_iff₀ (by linarith)]
    have h := mul_le_mul_of_nonneg_right hr'.le (show 0 ≤ a / 4 by positivity)
    nlinarith [show a = 2 - r from rfl]

/-- The trivial midpoint estimate already gives a one-sided factor two when
the value is in [1/2,1]. -/
theorem xor_trivial_factor_two (v : ℝ) (hlo : 1 / 2 ≤ v) (hhi : v ≤ 1) :
    v / 2 ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ v :=
  ⟨by linarith, hlo⟩

/-- Strict separation for Bell magnitude at any additive accuracy below 1/2. -/
theorem bell_additive_separation (d : ℝ) (hd : 0 ≤ d) (hd' : d < 1 / 2) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ 2 * ε + η < 1 ∧ η + d < 1 - 2 * ε - d := by
  let a := 1 - 2 * d
  refine ⟨a / 8, a / 4, ?_, ?_, ?_, ?_⟩ <;> dsimp [a] <;> linarith

/-- Bell multiplicative separation is valid even for a two-sided factor
approximation [v/r,r v], so it also covers the one-sided convention. -/
theorem bell_multiplicative_separation (r : ℝ) (hr : 1 ≤ r) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ 2 * ε + η < 1 ∧
      r * η < (1 - 2 * ε) / r := by
  have hp : 0 < r := by linarith
  let η := 1 / (4 * r ^ 2)
  have hη : 0 < η := by positivity
  refine ⟨1 / 8, η, by norm_num, hη, ?_, ?_⟩
  · have hη' : η ≤ 1 / 4 := by
      unfold η
      rw [div_le_iff₀ (by positivity : 0 < 4 * r ^ 2)]
      nlinarith [one_le_pow₀ hr (n := 2)]
    linarith
  · rw [lt_div_iff₀ hp]
    have hh : r * η * r = 1 / 4 := by unfold η; field_simp
    rw [hh]
    norm_num

#print axioms bell_value_eq_twice_win_sub_one
#print axioms xor_additive_separation
#print axioms xor_multiplicative_separation
#print axioms bell_additive_separation
#print axioms bell_multiplicative_separation

end Papers.LowTotalDegree.BCSHalting.ThreePlayerBellThresholds
