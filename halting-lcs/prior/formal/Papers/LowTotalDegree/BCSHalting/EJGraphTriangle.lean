module

public import Papers.LowTotalDegree.BCSHalting.EJVertexCodistance
import Mathlib.Tactic

/-! A single triangle in the proof of EJ Claim 5.7(a), with the exact
coefficients 5 and 3 from equations (5.8)–(5.10). -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJGraphTriangle

open HilbertSubgroupProjection
open scoped InnerProductSpace

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)

theorem side_projection_eq_vertex (P Q Z : Subgroup G)
    (_hZ : Z ≤ P ⊔ Q)
    (hZnorm : Z ≤ Subgroup.normalizer (P : Set G))
    (hQnorm : Q ≤ Subgroup.normalizer ((P ⊔ Z : Subgroup G) : Set G))
    (a : H) (ha : a ∈ fixed U (Q ⊔ Z)) :
    expectation U P a = expectation U (P ⊔ Q) a := by
  have haQ : a ∈ fixed U Q := fixed_anti U le_sup_left ha
  have haZ : a ∈ fixed U Z := fixed_anti U le_sup_right ha
  have hP : expectation U P a ∈ fixed U P := (fixed U P).starProjection_apply_mem a
  have hPZ : expectation U P a ∈ fixed U Z := by
    intro z hz
    change U z (expectation U P a) = _
    rw [expectation_normalizer U _ z (hZnorm hz), haZ z hz]
  have he : expectation U P a = expectation U (P ⊔ Z) a := by
    change expectation U P a = (fixed U (P ⊔ Z)).starProjection a
    symm
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := fixed U (P ⊔ Z))
      (by rw [fixed_sup]; exact ⟨hP, hPZ⟩)
      (fun b hb => Submodule.starProjection_inner_eq_zero a b (fixed_anti U le_sup_left hb))
  have hPQ : expectation U P a ∈ fixed U Q := by
    rw [he]
    intro q hq
    change U q (expectation U (P ⊔ Z) a) = _
    rw [expectation_normalizer U _ q (hQnorm hq), haQ q hq]
  change expectation U P a = (fixed U (P ⊔ Q)).starProjection a
  symm
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := fixed U (P ⊔ Q))
    (by rw [fixed_sup]; exact ⟨hP, hPQ⟩)
    (fun b hb => Submodule.starProjection_inner_eq_zero a b (fixed_anti U le_sup_left hb))

/-- The energy of the short edges plus twice the long edge energy is
controlled by the vertex-fixed pieces of the short edges and the
two endpoint off-root pieces of the long edge. -/
theorem triangle_energy_bound (X Y Z : Subgroup G)
    (hZ : Z ≤ X ⊔ Y)
    (hX : X ≤ Subgroup.normalizer ((Y ⊔ Z : Subgroup G) : Set G))
    (hY : Y ≤ Subgroup.normalizer ((X ⊔ Z : Subgroup G) : Set G))
    (hZX : Z ≤ Subgroup.normalizer (X : Set G))
    (hZY : Z ≤ Subgroup.normalizer (Y : Set G))
    (a b : H) (ha : a ∈ fixed U (X ⊔ Z)) (hb : b ∈ fixed U (Y ⊔ Z)) :
    ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * ‖a + b‖ ^ 2 ≤
      5 * (‖expectation U (X ⊔ Y) a‖ ^ 2 + ‖expectation U (X ⊔ Y) b‖ ^ 2) +
      3 * (‖(fixed U X)ᗮ.starProjection (a + b)‖ ^ 2 +
        ‖(fixed U Y)ᗮ.starProjection (a + b)‖ ^ 2) := by
  let V := fixed U (X ⊔ Y)
  let a₀ := expectation U (X ⊔ Y) a
  let b₀ := expectation U (X ⊔ Y) b
  let a₁ := a - a₀
  let b₁ := b - b₀
  have ha₀ : a₀ ∈ V := V.starProjection_apply_mem a
  have hb₀ : b₀ ∈ V := V.starProjection_apply_mem b
  have ha₁ : a₁ ∈ Vᗮ := V.sub_starProjection_mem_orthogonal a
  have hb₁ : b₁ ∈ Vᗮ := V.sub_starProjection_mem_orthogonal b
  have hVX : V ≤ fixed U (X ⊔ Z) := fixed_anti U (sup_le le_sup_left hZ)
  have hVY : V ≤ fixed U (Y ⊔ Z) := fixed_anti U (sup_le le_sup_right hZ)
  have hA : a₁ = (fixed U Y)ᗮ.starProjection (a + b) := by
    have h := side_projection_eq_vertex U Y X Z (by simpa [sup_comm] using hZ) hZY hX a ha
    have hbY : b ∈ fixed U Y := fixed_anti U le_sup_left hb
    change expectation U Y a = _ at h
    rw [sup_comm] at h
    rw [Submodule.starProjection_orthogonal_val, map_add,
      Submodule.starProjection_eq_self_iff.mpr hbY]
    change a - a₀ = a + b - (expectation U Y a + b)
    rw [h]
    change a - a₀ = a + b - (a₀ + b)
    abel
  have hB : b₁ = (fixed U X)ᗮ.starProjection (a + b) := by
    have h := side_projection_eq_vertex U X Y Z hZ hZX hY b hb
    have haX : a ∈ fixed U X := fixed_anti U le_sup_left ha
    rw [Submodule.starProjection_orthogonal_val, map_add,
      Submodule.starProjection_eq_self_iff.mpr haX]
    change b - b₀ = a + b - (a + expectation U X b)
    rw [h]
    change b - b₀ = a + b - (a + b₀)
    abel
  have hAB : ⟪a₁, b₁⟫_ℝ = 0 :=
    EJVertexCodistance.central_fixed_inner_eq_zero U X Y Z hZ hX _ _
      (sub_mem ha (hVX ha₀)) (sub_mem hb (hVY hb₀)) ha₁
  have hAsq := V.norm_sq_eq_add_norm_sq_starProjection a
  have hBsq := V.norm_sq_eq_add_norm_sq_starProjection b
  have hABsq := V.norm_sq_eq_add_norm_sq_starProjection (a + b)
  rw [Submodule.starProjection_orthogonal_val] at hAsq hBsq hABsq
  rw [map_add] at hABsq
  change ‖a‖ ^ 2 = ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 at hAsq
  change ‖b‖ ^ 2 = ‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 at hBsq
  change ‖a + b‖ ^ 2 = ‖a₀ + b₀‖ ^ 2 + ‖a + b - (a₀ + b₀)‖ ^ 2 at hABsq
  have he : a + b - (a₀ + b₀) = a₁ + b₁ := by dsimp [a₁, b₁]; abel
  rw [he, norm_add_sq_real a₁ b₁, hAB] at hABsq
  have hN := pow_le_pow_left₀ (norm_nonneg (a₀ + b₀)) (norm_add_le a₀ b₀) 2
  have hh : ‖a₀ + b₀‖ ^ 2 ≤ 2 * (‖a₀‖ ^ 2 + ‖b₀‖ ^ 2) := by
    nlinarith only [hN, sq_nonneg (‖a₀‖ - ‖b₀‖)]
  rw [← hA, ← hB]
  change _ ≤ 5 * (‖a₀‖ ^ 2 + ‖b₀‖ ^ 2) + _
  linarith only [hAsq, hBsq, hABsq, hh]

end Papers.LowTotalDegree.BCSHalting.EJGraphTriangle
