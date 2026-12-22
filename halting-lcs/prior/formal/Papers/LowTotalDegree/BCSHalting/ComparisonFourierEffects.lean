module

public import Papers.LowTotalDegree.BCSHalting.UnitaryFourierMeasurement
import Mathlib.Tactic

/-! Completion of the Fourier effects of the conditional means in the revised
comparison-row argument. The transform is the pinned Cslib Walsh transform. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Finset Cslib.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
  [PartialOrder R] [StarOrderedRing R] [PosSMulMono ℝ R]

theorem sum_fourierEffects_le_one (A : (ι → Bool) → R)
    (hA : ∀ a, star (A a) * A a ≤ 1) :
    ∑ u, star (fourierCoeff A u) * fourierCoeff A u ≤ 1 := by
  simp_rw [fourierCoeff_star]
  rw [mixed_fourier_parseval]
  calc
    _ ≤ (((2 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) • ∑ _ : ι → Bool, (1 : R) :=
      smul_le_smul_of_nonneg_left (sum_le_sum fun a _ => hA a) (by positivity)
    _ = 1 := by
      simp only [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
        inv_mul_cancel₀ (pow_ne_zero _ (two_ne_zero (α := ℝ))), one_smul]

open Classical in
/-- Every Fourier effect is dominated by the corresponding completed effect.
The missing mass is assigned to a fixed outcome rather than discarded. -/
theorem exists_completed_fourierMeasurement (A : (ι → Bool) → R)
    (hA : ∀ a, star (A a) * A a ≤ 1) (u₀ : ι → Bool) :
    ∃ M : Measurement (ι → Bool) R,
      ∀ u, star (fourierCoeff A u) * fourierCoeff A u ≤ M.effect u := by
  let E (u : ι → Bool) := star (fourierCoeff A u) * fourierCoeff A u
  let D : R := 1 - ∑ u, E u
  have hD : 0 ≤ D := sub_nonneg.mpr (sum_fourierEffects_le_one A hA)
  refine ⟨{ effect := fun u => E u + if u = u₀ then D else 0
            nonneg := fun u => add_nonneg (star_mul_self_nonneg _) (by split <;> simp_all)
            sum_effect := ?_ }, ?_⟩
  · simp [sum_add_distrib, D]
  · intro u
    change E u ≤ E u + _
    exact le_add_of_nonneg_right (by split <;> simp_all)

end Papers.LowTotalDegree.BCSHalting
