module

public import Papers.LowTotalDegree.BCSHalting.GaussianRationalSOSApproximation
import Mathlib.Tactic

/-! The actual effective §6 candidate admits a Gaussian-rational weighted
SOS certificate. Half its positive constant slack pays for exact
rationalization of the remaining finite Gram identity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.GaussianRationalSOSCandidate

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit GroupAlgebraSOSCertificate
open GroupAlgebraSOSSeparation GaussianRationalGroupAlgebra GaussianRationalSOSResidual
open GaussianRationalSOSApproximation
open scoped ComplexGroupAlgebraStar BigOperators

variable {G J : Type} [Group G] [Fintype J]

theorem rational_ofGroup (g : G) : Rational (ofGroup g) := by
  simpa using rational_smul_ofGroup (1 : Gaussian) g

theorem rational_defect (g : G) : Rational (defect g).val := by
  change Rational (gram (1 - ofGroup g))
  unfold gram
  have h := rational_one.sub (rational_ofGroup g)
  exact h.star.mul h

theorem rational_candidate (s : J → G) (g : G) (C β : ℚ) :
    Rational (candidate s g (C : ℝ) (β : ℝ)).val := by
  unfold candidate
  have h : Rational (∑ j, (defect (s j)).val) :=
    Rational.sum _ _ fun j _ => rational_defect (s j)
  have h' := (h.smul_rat C).sub (rational_defect g)
  have hβ := (rational_one (G := G)).smul_rat (β / 2)
  simpa only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sum,
    Rat.cast_div, Rat.cast_ofNat, identity] using h'.add hβ

theorem candidate_rationalSOS_of_bound (s : J → G) (g : G) (C β : ℚ) (hβ : 0 < β)
    (h : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ∀ (π : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H), ‖π g ξ - ξ‖ ^ 2 ≤ (C : ℝ) * ∑ j, ‖π (s j) ξ - ξ‖ ^ 2) :
    RationalSOS (candidate s g (C : ℝ) (β : ℝ)).val := by
  have hp : (0 : ℚ) < β / 2 := by positivity
  have hS := candidate_isSOS s g (C : ℝ) ((β / 2 : ℚ) : ℝ) (by exact_mod_cast hp) h
  have hr := rationalSOS_of_slack _ (rational_candidate s g C (β / 2)) hS
    (β / 4) (by positivity)
  have he : ((β / 4 : ℚ) : ℝ) • (1 : Alg G) +
      (candidate s g (C : ℝ) ((β / 2 : ℚ) : ℝ)).val =
        (candidate s g (C : ℝ) (β : ℝ)).val := by
    simp only [candidate, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      Rat.cast_div, Rat.cast_ofNat, identity]
    module
  rwa [he] at hr

end Papers.LowTotalDegree.BCSHalting.GaussianRationalSOSCandidate
