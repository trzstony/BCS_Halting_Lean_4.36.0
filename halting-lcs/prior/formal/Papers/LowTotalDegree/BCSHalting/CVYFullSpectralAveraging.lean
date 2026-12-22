module

public import Papers.LowTotalDegree.BCSHalting.CVYFullSpectralAmbientSlice
import Mathlib.Tactic

/-! Average one CVY spectral cut over finitely supported generator and
relator laws; the commutator energies are averaged before the square root. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullSpectralAveraging

open Matrix Finset CVYFullSpectralClipScalar CVYFullSpectralThreshold
open CVYFullSpectralAmbientSlice
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {n G : Type} [Fintype n] [DecidableEq n] [Fintype G]
local notation "M" => Matrix n n ℂ

theorem weighted_sqrt_le (μ E : G → ℝ) (hμ : ∀ s, 0 ≤ μ s) (hE : ∀ s, 0 ≤ E s)
    (hTotal : ∑ s, μ s = 1) : (∑ s, μ s * √(E s)) ≤ √(∑ s, μ s * E s) := by
  have h := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset G)
    hμ (fun s => mul_nonneg (hμ s) (hE s))
  rw [hTotal, Real.sqrt_one, one_mul] at h
  calc
    _ = ∑ s, √(μ s) * √(μ s * E s) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Real.sqrt_mul (hμ s), ← mul_assoc, Real.mul_self_sqrt (hμ s)]
    _ ≤ _ := h

theorem average_exchange (q : n → ℝ) (L : ThresholdLaw q) (μ : G → ℝ) (F : G → Sample n → ℝ) :
    (∑ S, L.mass S * ∑ s, μ s * F s S) = ∑ s, μ s * ∑ S, L.mass S * F s S := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun S _ => by ring

theorem generator_average (A : M) (hA : A.PosSemidef) (hcap : A ≤ 1)
    (L : ThresholdLaw (fun i => clip (hA.isHermitian.eigenvalues i)))
    (U : G → unitary M) (μ : G → ℝ) (hμ : ∀ s, 0 ≤ μ s) (hTotal : ∑ s, μ s = 1) :
    let W := tau (A * A * (1 - A * A))
    let E := ∑ s, μ s * normSq (A * (U s : M) - (U s : M) * A)
    (∑ S, L.mass S * ∑ s, μ s * normSq
      ((1 - projection hA.isHermitian S) * (U s : M) * projection hA.isHermitian S)) ≤
        4 * √W * √E + 4 * E := by
  dsimp only
  rw [average_exchange]
  let W := tau (A * A * (1 - A * A))
  let e (s : G) := normSq (A * (U s : M) - (U s : M) * A)
  have he (s : G) : 0 ≤ e s := by dsimp [e, normSq]; positivity
  calc
    _ ≤ ∑ s, μ s * (4 * √W * √(e s) + 4 * e s) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (leakage_mean_normalized A hA hcap L (U s)) (hμ s)
    _ = 4 * √W * (∑ s, μ s * √(e s)) + 4 * ∑ s, μ s * e s := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (weighted_sqrt_le μ e hμ he hTotal) (by positivity))
      le_rfl

theorem relator_average {A : M} (hA : A.IsHermitian)
    (L : ThresholdLaw (fun i => clip (hA.eigenvalues i))) (R : G → M)
    (ν : G → ℝ) (hν : ∀ r, 0 ≤ ν r) :
    (∑ S, L.mass S * ∑ r, ν r * normSq (R r * projection hA S)) ≤
      2 * ∑ r, ν r * normSq (R r * A) := by
  rw [average_exchange, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (right_mean_normalized hA L (R r)) (hν r)

end Papers.LowTotalDegree.BCSHalting.CVYFullSpectralAveraging
