module

public import Papers.LowTotalDegree.BCSHalting.TraceVectorFourier
public import CslibFrontier.Foundations.Quantum.Algebra.CharacterFamily
import Mathlib.Tactic

/-! Measurement effects for the actual extension-field Fourier coefficients
in the comparison mask identity. Missing mass is assigned to one outcome. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TraceCharacter

open Cslib.Quantum Finset

variable {F I R : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] [Fintype I]
  [Ring R] [Algebra ℝ R] [StarRing R] [StarModule ℝ R]

theorem star_coeff (f : (I → F) → R) (a : I → F) :
    star (coeff f a) = coeff (fun x => star (f x)) a := by
  simp only [coeff, star_smul, star_trivial, star_sum]

open Classical in
theorem sum_fourierEffects (f : (I → F) → R) :
    (∑ a, star (coeff f a) * coeff f a) =
      ((Fintype.card (I → F) : ℝ)⁻¹) • ∑ x, star (f x) * f x := by
  simp only [star_coeff, ordered_parseval]

variable [PartialOrder R] [StarOrderedRing R] [PosSMulMono ℝ R]

open Classical in
theorem sum_fourierEffects_le_one (f : (I → F) → R)
    (hf : ∀ a, star (f a) * f a ≤ 1) :
    ∑ a, star (coeff f a) * coeff f a ≤ 1 := by
  rw [sum_fourierEffects]
  let n : ℝ := Fintype.card (I → F)
  have he : Nonempty (I → F) := ⟨0⟩
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos (α := I → F)
  change n⁻¹ • _ ≤ 1
  calc
    _ ≤ n⁻¹ • ∑ _ : I → F, (1 : R) :=
      smul_le_smul_of_nonneg_left (sum_le_sum fun a _ => hf a) (inv_nonneg.mpr hn.le)
    _ = 1 := by
      rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      change (n⁻¹ * n) • (1 : R) = 1
      rw [inv_mul_cancel₀ hn.ne', one_smul]

open Classical in
theorem exists_completed_measurement (f : (I → F) → R)
    (hf : ∀ a, star (f a) * f a ≤ 1) (a₀ : I → F) :
    ∃ M : Measurement (I → F) R, ∀ a, star (coeff f a) * coeff f a ≤ M.effect a := by
  let E (a : I → F) := star (coeff f a) * coeff f a
  let D := 1 - ∑ a, E a
  have hD : 0 ≤ D := sub_nonneg.mpr (sum_fourierEffects_le_one f hf)
  refine ⟨{ effect := fun a => E a + if a = a₀ then D else 0
            nonneg := fun a => add_nonneg (star_mul_self_nonneg _) (by split <;> simp_all)
            sum_effect := ?_ }, ?_⟩
  · simp [sum_add_distrib, D]
  · intro a
    change E a ≤ E a + _
    exact le_add_of_nonneg_right (by split <;> simp_all)

end Papers.LowTotalDegree.BCSHalting.TraceCharacter
