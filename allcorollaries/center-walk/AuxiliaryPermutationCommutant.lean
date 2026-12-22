import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

set_option autoImplicit false

namespace HaltingLCS.CenterWalk

open Matrix
open scoped BigOperators

noncomputable section

variable {J G : Type} [Fintype J] [DecidableEq J] [Group G]
  (σ : G →* Equiv.Perm J)

omit [Fintype J] in
/-- Two-transitivity gives precisely two orbit values for a fixed
coefficient matrix. Neither a choice of basis of the mean-zero space
nor Schur's lemma is needed for this calculation. -/
theorem permutation_commutant_two_orbits (i₀ j₀ : J) (hne : i₀ ≠ j₀)
    (hTrans : ∀ i j k l : J, i ≠ j → k ≠ l → ∃ g, σ g i = k ∧ σ g j = l)
    (X : Matrix J J ℂ) (hX : ∀ g i j, X (σ g i) (σ g j) = X i j) :
    X = (X i₀ i₀ - X i₀ j₀) • (1 : Matrix J J ℂ) +
      X i₀ j₀ • Matrix.of (fun _ _ : J => 1) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    have hdiag (i : J) : X i i = X i₀ i₀ := by
      by_cases hi : i = i₀
      · rw [hi]
      obtain ⟨g, hg, -⟩ := hTrans i₀ j₀ i i₀ hne hi
      rw [← hg, hX]
    simp only [ite_true, mul_one, sub_add_cancel]
    exact hdiag i
  · obtain ⟨g, hg, hh⟩ := hTrans i₀ j₀ i j hne hij
    simp only [hij, ite_false, mul_zero, zero_add]
    rw [← hg, ← hh, hX]

/-- On vectors of mean zero, the rank-one all-ones term vanishes, so
every invariant matrix acts as a scalar on the reduced representation. -/
theorem permutation_commutant_reduced_scalar (i₀ j₀ : J) (hne : i₀ ≠ j₀)
    (hTrans : ∀ i j k l : J, i ≠ j → k ≠ l → ∃ g, σ g i = k ∧ σ g j = l)
    (X : Matrix J J ℂ) (hX : ∀ g i j, X (σ g i) (σ g j) = X i j)
    (v : J → ℂ) (hv : ∑ j, v j = 0) :
    X *ᵥ v = (X i₀ i₀ - X i₀ j₀) • v := by
  conv_lhs => rw [permutation_commutant_two_orbits σ i₀ j₀ hne hTrans X hX]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have he : Matrix.of (fun _ _ : J => (1 : ℂ)) *ᵥ v = 0 := by
    funext i
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.zero_apply] using hv
  rw [he, smul_zero, add_zero]

end

end HaltingLCS.CenterWalk
