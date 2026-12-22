module

public import Papers.LowTotalDegree.BCSHalting.GroupAlgebraGNS
public import Papers.LowTotalDegree.BCSHalting.KazhdanDisplacement
import Mathlib.Tactic

/-! Existence of the finite group-algebra SOS certificate from the
uniform Hilbert-space displacement inequality. The positivity proof is
the actual separating-functional GNS argument. Finding a certificate
by decidable search is separate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSCertificate

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit GroupAlgebraSOSSeparation
open GroupAlgebraPositiveFunctional GroupAlgebraGNS
open scoped ComplexGroupAlgebraStar BigOperators

variable {G J : Type} [Group G] [Fintype J]

def hermitianExpectation (φ : State G) : Hermitian G →ₗ[ℝ] ℝ :=
  Complex.reLm.comp
    ((φ.expectation.restrictScalars ℝ).comp (selfAdjoint.submodule ℝ (Alg G)).subtype)

@[simp] theorem hermitianExpectation_apply (φ : State G) (x : Hermitian G) :
    hermitianExpectation φ x = (φ.expectation x.val).re := rfl

@[simp] theorem expectation_identity (φ : State G) : hermitianExpectation φ identity = 1 := by
  simp [identity, φ.normalized]

theorem expectation_defect (φ : State G) (g : G) :
    hermitianExpectation φ (defect g) = ‖representation φ g (cyclic φ) - cyclic φ‖ ^ 2 :=
  defect_displacement φ g

theorem expectation_candidate (φ : State G) (s : J → G) (g : G) (C β : ℝ) :
    hermitianExpectation φ (candidate s g C β) =
      C * (∑ j, ‖representation φ (s j) (cyclic φ) - cyclic φ‖ ^ 2) -
        ‖representation φ g (cyclic φ) - cyclic φ‖ ^ 2 + β / 2 := by
  simp only [candidate, map_add, map_sub, map_smul, map_sum, expectation_defect,
    expectation_identity, smul_eq_mul, mul_one]

/-- The precise finite SOS existence theorem, using the stated universal
quadratic-form inequality on complete Hilbert spaces. -/
theorem candidate_isSOS (s : J → G) (g : G) (C β : ℝ) (hβ : 0 < β)
    (h : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ∀ (π : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H), ‖π g ξ - ξ‖ ^ 2 ≤ C * ∑ j, ‖π (s j) ξ - ξ‖ ^ 2) :
    IsSOS (candidate s g C β).val := by
  by_contra hn
  obtain ⟨φ, hφ⟩ := candidate_state s g C β hβ.le hn
  have hzero : hermitianExpectation φ (candidate s g C β) = 0 := by
    rw [hermitianExpectation_apply, hφ, Complex.zero_re]
  rw [expectation_candidate] at hzero
  have hbound := h (Hilbert φ) (representation φ) (cyclic φ)
  linarith

/-- The projection-to-invariants form of a Kazhdan estimate implies the
certificate, with the manuscript's 4/κ² coefficient. -/
theorem candidate_isSOS_of_kazhdan_projection (s : J → G) (g : G) (C β κ : ℝ)
    (hβ : 0 < β) (hκ : 0 < κ) (hC : 4 / κ ^ 2 ≤ C)
    (hProjected : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ∀ (π : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H),
      ∃ ξfix : H, (∀ g, π g ξfix = ξfix) ∧
        ∃ j, κ * ‖ξ - ξfix‖ ≤ ‖π (s j) (ξ - ξfix) - (ξ - ξfix)‖) :
    IsSOS (candidate s g C β).val := by
  apply candidate_isSOS s g C β hβ
  intro H _ _ _ π ξ
  obtain ⟨ξfix, hfix, hLower⟩ := hProjected H π ξ
  let energy := ∑ j, ‖π (s j) ξ - ξ‖ ^ 2
  have hE : 0 ≤ energy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hUpper (j : J) : ‖π (s j) ξ - ξ‖ ≤ Real.sqrt energy := by
    apply (Real.le_sqrt (norm_nonneg _) hE).2
    exact Finset.single_le_sum (fun i _ => sq_nonneg ‖π (s i) ξ - ξ‖) (Finset.mem_univ j)
  have hd := KazhdanDisplacement.displacement_bound (fun g => π g) s ξ ξfix hfix
    κ (Real.sqrt energy) hκ hLower hUpper g
  calc
    ‖π g ξ - ξ‖ ^ 2 ≤ (2 * Real.sqrt energy / κ) ^ 2 := by
      gcongr
    _ = (4 / κ ^ 2) * energy := by
      rw [div_pow, mul_pow, Real.sq_sqrt hE]
      ring
    _ ≤ C * energy := mul_le_mul_of_nonneg_right hC hE

end Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSCertificate
