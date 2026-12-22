module

public import Papers.LowTotalDegree.BCSHalting.ManuscriptStructureSemidirect
public import Papers.LowTotalDegree.BCSHalting.EJPOneProjection
import Mathlib.Tactic

/-! Turn the exact bounded-displacement estimates into positive,
computably supplied Kazhdan constants for the finite alphabets. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ManuscriptStructurePropertyT

open Set MatrixMachineWitness MatrixGroupGeneration MatrixRationalSOSSearch MatrixSOSKazhdanInputs
open EJMachineDisplacement EJKazhdanScalars EJDiagonalAssembly EJDiagonalKazhdan
open EJPrecisionBounds HilbertSubgroupProjection EJPOneProjection ManuscriptStructureSemidirect
open MatrixBlockKazhdanConstants

variable {G S K : Type} [Group G] [Finite S] [Nonempty S]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- An all-elements displacement factor B gives the exact Kazhdan lower
bound 1/B on the same nonempty finite alphabet. -/
theorem kazhdan_of_uniform (gen : S → G) (B : ℝ) (hB : 0 < B)
    (π : G →* K ≃ₗᵢ[ℂ] K) (ξ : K)
    (hUniform : ∀ δ, 0 ≤ δ → (∀ s, ‖π (gen s) ξ - ξ‖ ≤ δ) →
      ∀ g, ‖π g ξ - ξ‖ ≤ B * δ)
    (hξ : ξ ∈ (fixed π ⊤)ᗮ) :
    ∃ s, (1 / B) * ‖ξ‖ ≤ ‖π (gen s) ξ - ξ‖ := by
  let f : S → ℝ := fun s => ‖π (gen s) ξ - ξ‖
  obtain ⟨δ, hδ⟩ := (Set.finite_range f).isCompact.exists_isGreatest (Set.range_nonempty f)
  rcases hδ.1 with ⟨s, rfl⟩
  have hp := fixed_distance_of_orbit π ⊤ ξ (B * f s) (by positivity)
    (fun g _ => hUniform (f s) (norm_nonneg _) (fun t => hδ.2 (Set.mem_range_self t)) g)
  rw [Submodule.starProjection_eq_self_iff.mpr hξ] at hp
  refine ⟨s, ?_⟩
  rw [one_div, ← div_eq_inv_mul]
  exact (div_le_iff₀ hB).2 (by simpa [mul_comm] using hp)

/-- Computable rational lower bound from a natural-number majorant. -/
def inverseNat (b : ℕ) : ℚ := 1 / (b : ℚ)

theorem inverseNat_pos (b : ℕ) (hb : 0 < b) : 0 < inverseNat b := by
  unfold inverseNat
  positivity

variable (K)

/-- H with its manuscript alphabet and a positive rational Kazhdan bound. -/
theorem h_kazhdan (n : ℕ) (π : group (n + 1) (hLabel (n + 1)) →* K ≃ₗᵢ[ℂ] K)
    (ξ : K) (hξ : ξ ∈ (fixed π ⊤)ᗮ) :
    ∃ s : HLetter (n + 1),
      (inverseNat (hFactor n) : ℝ) * ‖ξ‖ ≤
        ‖π (denote (n + 1) (hLabel (n + 1)) [(s, false)]) ξ - ξ‖ := by
  have hp : 0 < hFactor n := by unfold hFactor diagonalMajorant; omega
  rw [inverseNat, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  apply kazhdan_of_uniform _ _ (by exact_mod_cast hp) π ξ _ hξ
  exact fun δ hδ hGen g => (h_uniform (n + 1) π ξ δ hGen g).trans
    (mul_le_mul_of_nonneg_right (h_le_factor n) hδ)

/-- The exact finite generator union of H ⋊ P has this rational bound. -/
theorem full_kazhdan (n : ℕ) (π : Full n →* K ≃ₗᵢ[ℂ] K)
    (ξ : K) (hξ : ξ ∈ (fixed π ⊤)ᗮ) :
    ∃ s : Letter n, (inverseNat (fullMajorant n) : ℝ) * ‖ξ‖ ≤
      ‖π (denote n id [(s, false)]) ξ - ξ‖ := by
  rw [inverseNat, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  apply kazhdan_of_uniform _ _ (by exact_mod_cast fullMajorant_pos n) π ξ _ hξ
  exact fun δ hδ hGen g => (full_uniform n π ξ δ hGen g).trans
    (mul_le_mul_of_nonneg_right (fullCoefficient_le n) hδ)

end Papers.LowTotalDegree.BCSHalting.ManuscriptStructurePropertyT
