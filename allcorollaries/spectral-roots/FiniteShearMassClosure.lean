import FiniteColumnSpectrum
import LinearShearDegrees

/-! Finite integration of the degree drift and unit-shear tie estimates.
The capped character event is retained as an explicit error mass. -/

noncomputable section

namespace HaltingLCS.SpectralRoots.FiniteShearMassClosure

open FiniteColumnSpectrum LinearShearDegrees
open scoped BigOperators
open Finset

variable {V H R : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Ring R] [Algebra (ZMod 2) R]
variable (U : Action V H) (D : Submodule (ZMod 2) R) [Fintype D]
variable (n : ℕ) (c : Dual V → Character R × Character R)

def zeroEvent : Set (Dual V) := {l | pairLevel D n (c l) = 0}

def tieEvent : Set (Dual V) := {l | tied D n (c l)}

def uniqueEvent : Set (Dual V) := {l | unique D n (c l)}

def capEvent : Set (Dual V) := {l | pairLevel D n (c l) = n + 1}

def shearTieEvent (b : Bool) : Set (Dual V) :=
  {l | tied D n (orientedShear b (1 : R) (c l))}

open Classical in
private theorem expect_half_indicator (v : H) (E : Set (Dual V)) :
    expect U v (fun k => if k ∈ E then 1 / 2 else 0) = mass U v E / 2 := by
  conv_rhs => rw [div_eq_inv_mul]
  rw [← expect_indicator, ← expect_mul_left]
  congr 1
  funext k
  split <;> norm_num

omit [Fintype ↥D] in
theorem partition_mass (v : H) :
    mass U v (zeroEvent D n c) + mass U v (tieEvent D n c) +
    mass U v (uniqueEvent D n c) + mass U v (capEvent D n c) = ‖v‖ ^ 2 := by
  classical
  rw [← expect_indicator, ← expect_indicator, ← expect_add,
    ← expect_indicator, ← expect_add, ← expect_indicator, ← expect_add]
  trans expect U v (fun _ => 1)
  · apply congrArg (expect U v)
    funext k
    have hp := tied_unique_partition D n (c k)
    by_cases h0 : pairLevel D n (c k) = 0 <;>
      by_cases ht : tied D n (c k) <;>
      by_cases hu : unique D n (c k) <;>
      by_cases hc : pairLevel D n (c k) = n + 1 <;>
      simp [zeroEvent, tieEvent, uniqueEvent, capEvent, h0, ht, hu, hc] at hp ⊢
  · rw [FiniteColumnSpectrum.expect_const, mul_one]

/-- Average the pointwise drift and tie estimates under the same
spectral law; no infinite measure or limiting argument is assumed. -/
theorem budget_with_zero_mass (v : H) (hv : ‖v‖ = 1) (δ : ℝ)
    (hScore : ∀ (o : Bool) (a : D),
      expect U v (fun l => orientationScore D n o (a : R) (c l)) ≤ δ)
    (hTie : ∀ o : Bool,
      mass U v (shearTieEvent D n c o) ≤ mass U v (tieEvent D n c) + δ) :
    1 ≤ 7 * mass U v (zeroEvent D n c) + 8 * δ + mass U v (capEvent D n c) := by
  classical
  have hcard : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hsum (o : Bool) :
      (∑ a : D, expect U v (fun l => orientationScore D n o (a : R) (c l))) ≤
        (Fintype.card D : ℝ) * δ := by
    calc
      _ ≤ ∑ _a : D, δ := sum_le_sum (fun a _ => hScore o a)
      _ = _ := by simp [nsmul_eq_mul]
  have hUpper : expect U v (fun l => averagedScore D n (c l)) ≤ δ := by
    simp only [averagedScore, div_eq_inv_mul, expect_mul_left, expect_add, expect_sum]
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hsum false, hsum true]
  have hLower : mass U v (tieEvent D n c) / 2 - mass U v (zeroEvent D n c) ≤
      expect U v (fun l => averagedScore D n (c l)) := by
    rw [← expect_half_indicator, ← expect_indicator, ← expect_sub]
    apply expect_mono U v
    intro l
    by_cases ht : tied D n (c l) <;> by_cases h0 : pairLevel D n (c l) = 0 <;>
      simpa [tieEvent, zeroEvent, ht, h0] using averagedScore_bound D n (c l)
  have hTieLower : mass U v (uniqueEvent D n c) / 2 ≤
      (mass U v (shearTieEvent D n c false) + mass U v (shearTieEvent D n c true)) / 2 := by
    conv_rhs => rw [div_eq_inv_mul]
    rw [← expect_half_indicator, ← expect_indicator, ← expect_indicator, ← expect_add,
      ← expect_mul_left]
    apply expect_mono U v
    intro l
    conv_rhs => rw [← div_eq_inv_mul]
    have hp := coefficient_one_tie_average D n (c l)
    by_cases hu : unique D n (c l) <;>
      by_cases ht0 : tied D n (orientedShear false (1 : R) (c l)) <;>
      by_cases ht1 : tied D n (orientedShear true (1 : R) (c l)) <;>
      simp [uniqueEvent, shearTieEvent, hu, ht0, ht1] at hp ⊢
    all_goals exact hp
  have hp := partition_mass U D n c v
  rw [hv, one_pow] at hp
  linarith only [hUpper, hLower, hTieLower, hTie false, hTie true, hp]

theorem budget (v : H) (hv : ‖v‖ = 1) (δ : ℝ)
    (hScore : ∀ (o : Bool) (a : D),
      expect U v (fun l => orientationScore D n o (a : R) (c l)) ≤ δ)
    (hTie : ∀ o : Bool,
      mass U v (shearTieEvent D n c o) ≤ mass U v (tieEvent D n c) + δ)
    (hZero : mass U v (zeroEvent D n c) ≤ δ ^ 2 / 2) :
    1 ≤ 7 * (δ ^ 2 / 2) + 8 * δ + mass U v (capEvent D n c) := by
  have hs := budget_with_zero_mass U D n c v hv δ hScore hTie
  linarith only [hs, hZero]

end HaltingLCS.SpectralRoots.FiniteShearMassClosure
