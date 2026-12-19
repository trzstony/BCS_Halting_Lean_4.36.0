module

public import CslibFrontier.Foundations.Quantum.Algebra.FourierMeasurement
import Mathlib.Tactic

/-! Walsh measurement for general unitaries, needed for main.tex's stability appendix.
Outcomes use the positive effects `T†T`, not `T²`. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Finset Cslib.BitString Cslib.Quantum
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem mixed_fourier_parseval (A B : (ι → Bool) → R) :
    ∑ u, fourierCoeff A u * fourierCoeff B u =
      (((2 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) • ∑ a, A a * B a := by
  simp only [fourierCoeff, smul_mul_smul_comm, ← smul_sum, sum_walshSum_mul_walshSum]
  rw [← Complex.coe_smul, smul_smul, ← Complex.coe_smul]
  congr 1
  push_cast
  field_simp

variable [StarRing R] [StarModule ℂ R]

theorem fourierCoeff_star (A : (ι → Bool) → R) (u : ι → Bool) :
    star (fourierCoeff A u) = fourierCoeff (fun a => star (A a)) u := by
  simp only [fourierCoeff, ← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
    walshSum, star_sum]

/-- Normalization only uses `A(a)† A(a)=1`, and does not require self-adjoint inputs. -/
theorem sum_adjoint_fourier_mul_self (A : (ι → Bool) → R)
    (hA : ∀ a, star (A a) * A a = 1) :
    ∑ u, star (fourierCoeff A u) * fourierCoeff A u = 1 := by
  simp_rw [fourierCoeff_star]
  rw [mixed_fourier_parseval]
  simp only [hA, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_cancel₀ (pow_ne_zero _ (two_ne_zero (α := ℝ))), one_smul]

variable [PartialOrder R] [StarOrderedRing R]

noncomputable def unitaryFourierMeasurement (A : (ι → Bool) → R)
    (hA : ∀ a, star (A a) * A a = 1) : Measurement (ι → Bool) R where
  effect u := star (fourierCoeff A u) * fourierCoeff A u
  nonneg u := star_mul_self_nonneg (fourierCoeff A u)
  sum_effect := sum_adjoint_fourier_mul_self A hA

end Papers.LowTotalDegree.BCSHalting
