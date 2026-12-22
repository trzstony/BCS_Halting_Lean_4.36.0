import RootColumnShears
import Mathlib.Tactic

/-! The exact scalar closure of the first-nonzero-degree argument and
its conversion to the displacement of the original vector. -/

noncomputable section

namespace HaltingLCS.SpectralRoots

open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
open scoped InnerProductSpace

/-- The constants in §6.1 Step 2, after establishing the TV,
translation-mass, and randomized-shear inequalities. -/
theorem shear_ninth_from_masses (δ p₀ pₜ pᵤ : ℝ) (hδ : 0 ≤ δ)
    (hpart : p₀ + pₜ + pᵤ = 1)
    (hzero : p₀ ≤ δ ^ 2 / 2)
    (haverage : pₜ / 2 - p₀ ≤ δ)
    (hunit : pᵤ / 2 ≤ pₜ + δ) :
    (1/9 : ℝ) ≤ δ := by
  have h : 1 ≤ 7*p₀ + 8*δ := by linarith only [hpart, haverage, hunit]
  by_contra! hd
  have hsq : δ^2 ≤ δ/9 := by
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hd.le)]
  linarith only [h,hzero,hsq,hd]

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [CompleteSpace H]

/-- Commuting with the invariant projection is enough to transfer
the fixed-input displacement upper bounds to the projected residual. -/
theorem normalizer_residual_move (U : G →* H ≃ₗᵢ[ℝ] H) (N : Subgroup G)
    (v : H) (g : G) (hg : g ∈ Subgroup.normalizer (N : Set G)) :
    ‖U g ((fixed U N)ᗮ.starProjection v) - (fixed U N)ᗮ.starProjection v‖ ≤
      ‖U g v - v‖ := by
  let R := (fixed U N)ᗮ.starProjection
  have h (x : H) : U g (R x) = R (U g x) := by
    dsimp only [R]
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val, map_sub]
    change U g x - U g (expectation U N x) = U g x - expectation U N (U g x)
    rw [expectation_normalizer U N g hg x]
  change ‖U g (R v) - R v‖ ≤ _
  rw [h, ← map_sub]
  exact (fixed U N)ᗮ.norm_starProjection_apply_le _

/-- Relative spectral-gap interface: once the 1/9 shear estimate
on the orthogonal complement is proved, the original vector satisfies
the exact 18ε displacement on the whole translation subgroup. -/
theorem translation_move_le_eighteen (U : G →* H ≃ₗᵢ[ℝ] H)
    (N : Subgroup G) (tests : Set G)
    (hNorm : tests ⊆ Subgroup.normalizer (N : Set G))
    (hRelative : ∀ ξ ∈ (fixed U N)ᗮ, ∃ g ∈ tests,
      (1/9 : ℝ) * ‖ξ‖ ≤ ‖U g ξ - ξ‖)
    (v : H) (ε : ℝ) (hTests : ∀ g ∈ tests, ‖U g v - v‖ ≤ ε)
    (g : G) (hg : g ∈ N) :
    ‖U g v - v‖ ≤ 18*ε := by
  let w := (fixed U N)ᗮ.starProjection v
  have hw : w ∈ (fixed U N)ᗮ := (fixed U N)ᗮ.starProjection_apply_mem v
  obtain ⟨t,ht,hm⟩ := hRelative w hw
  have h := hm.trans ((normalizer_residual_move U N v t (hNorm ht)).trans (hTests t ht))
  have he : U g w - w = U g v - v := by
    change U g ((fixed U N)ᗮ.starProjection v) - (fixed U N)ᗮ.starProjection v = _
    rw [Submodule.starProjection_orthogonal_val, map_sub]
    change U g v - U g (expectation U N v) - (v - expectation U N v) = _
    have hx : U g (expectation U N v) = expectation U N v :=
      (fixed U N).starProjection_apply_mem v g hg
    rw [hx, sub_sub_sub_cancel_right]
  calc
    _ = ‖U g w - w‖ := by rw [he]
    _ ≤ ‖U g w‖ + ‖w‖ := norm_sub_le _ _
    _ ≤ _ := by rw [(U g).norm_map]; linarith

end HaltingLCS.SpectralRoots
