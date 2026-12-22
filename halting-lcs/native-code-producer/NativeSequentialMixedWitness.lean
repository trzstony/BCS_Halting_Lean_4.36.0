import NativeSequentialPathScore
import Papers.LowTotalDegree.Spectral

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeSequentialUnitaryDensity
open Matrix
open scoped BigOperators ComplexOrder
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The trace pairing of a Gram factor is the sum of its column energies. -/
theorem trace_gram_energy (C : Matrix m m ℂ) :
    (C * Cᴴ).trace.re = ∑ j, energy (fun i => C i j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, energy]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re, Complex.normSq_apply]

theorem trace_branch_gram (C M : Matrix m m ℂ) :
    (M * (C * Cᴴ) * Mᴴ).trace.re =
      ∑ j, energy (M *ᵥ (fun i => C i j)) := by
  rw [← Matrix.mul_assoc M C Cᴴ, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul, trace_gram_energy]
  rfl

/-- Weighted accepted branch energy (unnormalized state). -/
noncomputable def accumulatedEnergy (L : List (ℚ × Matrix m m ℂ)) (v : m → ℂ) : ℝ :=
  (L.map fun b => (b.1 : ℝ) * energy (b.2 *ᵥ v)).sum

theorem accumulatedEnergy_zero (L : List (ℚ × Matrix m m ℂ)) :
    accumulatedEnergy L 0 = 0 := by
  simp [accumulatedEnergy,energy]

/-- For strict payoff recognition there is no need to purify a mixed state:
one of the finitely many Gram columns has at least the strict threshold
after normalization. This works for arbitrary finite adaptive branches. -/
theorem mixed_strict_of_gram (L : List (ℚ × Matrix m m ℂ)) (C : Matrix m m ℂ)
    (t : ℝ) (ht : t * (C * Cᴴ).trace.re <
      (L.map fun b => (b.1 : ℝ) * (b.2 * (C * Cᴴ) * b.2ᴴ).trace.re).sum) :
    ∃ v : m → ℂ, v ≠ 0 ∧ t < accumulatedEnergy L v / energy v := by
  classical
  rw [trace_gram_energy,Finset.mul_sum] at ht
  have hs : (L.map fun b => (b.1 : ℝ) *
        (b.2 * (C * Cᴴ) * b.2ᴴ).trace.re).sum =
      ∑ j, accumulatedEnergy L (fun i => C i j) := by
    clear ht
    induction L with
    | nil => simp [accumulatedEnergy]
    | cons b L ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih,trace_branch_gram,Finset.mul_sum,← Finset.sum_add_distrib]
      rfl
  rw [hs] at ht
  by_contra! h
  have hsum : (∑ j, accumulatedEnergy L (fun i => C i j)) ≤
      ∑ j, t * energy (fun i => C i j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hz : (fun i => C i j) = 0
    · rw [hz,accumulatedEnergy_zero]
      simp [energy]
    · have hp := energy_pos hz
      exact (div_le_iff₀ hp).mp (h _ hz)
  exact (not_lt_of_ge hsum) ht

theorem mixed_strict_witness (L : List (ℚ × Matrix m m ℂ)) (ρ : Matrix m m ℂ)
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) (t : ℝ)
    (ht : t < (L.map fun b => (b.1 : ℝ) * (b.2 * ρ * b.2ᴴ).trace.re).sum) :
    ∃ v : m → ℂ, v ≠ 0 ∧ t < accumulatedEnergy L v / energy v := by
  let C := Papers.LowTotalDegree.Joint.Spec.sqrtM hρ.isHermitian
  have hC : Cᴴ = C := (Papers.LowTotalDegree.Joint.Spec.sqrtM_herm hρ.isHermitian).eq
  have hCC : C * Cᴴ = ρ := by
    rw [hC]
    exact Papers.LowTotalDegree.Joint.Spec.sqrtM_mul_self _ hρ
  apply mixed_strict_of_gram L C t
  rw [hCC,h₁]
  simpa using ht

end HaltingLCS.NativeSequentialUnitaryDensity
#print axioms HaltingLCS.NativeSequentialUnitaryDensity.mixed_strict_witness
