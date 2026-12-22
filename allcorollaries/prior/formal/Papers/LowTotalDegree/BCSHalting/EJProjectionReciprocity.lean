module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic

/-! The codistance passage in EJ Theorem 5.5. Formulated directly
with projections and the quantitative 12/13 bound. It is intended
for the closed span of the constant and vertex-fixed subspaces. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJProjectionReciprocity

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If the pair of perpendicular subspaces has squared cosine at
most 12/13, the original pair has at least a 1/13 squared distance.
The proof uses the closed, dense range of the cross-projection. -/
theorem lower_projection_complement_in (D W K : Submodule ℝ H)
    [D.HasOrthogonalProjection] [W.HasOrthogonalProjection] [K.HasOrthogonalProjection]
    (hDK : D ≤ K) (hWK : W ≤ K)
    (hAngle : ∀ g ∈ K ⊓ Dᗮ, ‖Wᗮ.starProjection g‖ ^ 2 ≤ (12 / 13 : ℝ) * ‖g‖ ^ 2)
    (d : H) (hd : d ∈ D) (hd0 : d ∈ (D ⊓ W)ᗮ) :
    ‖d‖ ^ 2 / 13 ≤ ‖Wᗮ.starProjection d‖ ^ 2 := by
  let B := K ⊓ Wᗮ
  let F : B →L[ℝ] D := D.orthogonalProjectionOnto ∘L B.subtypeL
  have hNorm (b : B) : ‖b‖ ^ 2 ≤ 13 * ‖F b‖ ^ 2 := by
    let a : H := b
    let g := Dᗮ.starProjection a
    have hg : g ∈ Dᗮ := Dᗮ.starProjection_apply_mem a
    have hgK : g ∈ K := by
      change Dᗮ.starProjection a ∈ K
      rw [Submodule.starProjection_orthogonal_val]
      exact sub_mem b.property.1 (hDK (D.starProjection_apply_mem a))
    have hG := hAngle g ⟨hgK, hg⟩
    have he : ⟪a, g⟫_ℝ = ‖g‖ ^ 2 := by
      have hh := Submodule.starProjection_inner_eq_zero a g hg
      change ⟪a - g, g⟫_ℝ = 0 at hh
      rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at hh
      exact hh
    have hf : ⟪a, Wᗮ.starProjection g⟫_ℝ = ‖g‖ ^ 2 := by
      rw [← Wᗮ.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr b.property.2, he]
    have hUpper : ‖g‖ ^ 2 ≤ ‖a‖ * ‖Wᗮ.starProjection g‖ :=
      hf.ge.trans (real_inner_le_norm _ _)
    have hSq := pow_le_pow_left₀ (sq_nonneg _) hUpper 2
    rw [mul_pow] at hSq
    have hG' := mul_le_mul_of_nonneg_left hG (sq_nonneg ‖a‖)
    have hRatio : ‖g‖ ^ 2 ≤ (12 / 13 : ℝ) * ‖a‖ ^ 2 := by
      by_contra! h
      have hP : 0 < ‖g‖ ^ 2 := lt_of_le_of_lt (by positivity) h
      have ht := mul_lt_mul_of_pos_right h hP
      nlinarith only [hSq, hG', ht]
    have hSplit := D.norm_sq_eq_add_norm_sq_starProjection a
    change ‖b‖ ^ 2 = ‖F b‖ ^ 2 + ‖g‖ ^ 2 at hSplit
    change ‖g‖ ^ 2 ≤ (12 / 13 : ℝ) * ‖b‖ ^ 2 at hRatio
    linarith only [hSplit, hRatio]
  have hAnti : AntilipschitzWith 4 F := by
    apply F.antilipschitz_of_bound
    intro b
    change ‖b‖ ≤ 4 * ‖F b‖
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow]
    nlinarith only [hNorm b, sq_nonneg ‖F b‖]
  have hKc : IsClosed (K : Set H) := by
    rw [← K.orthogonal_orthogonal]
    exact Kᗮ.isClosed_orthogonal
  let _ : CompleteSpace B := (hKc.inter W.isClosed_orthogonal).completeSpace_coe
  have hDc : IsClosed (D : Set H) := by
    rw [← D.orthogonal_orthogonal]
    exact Dᗮ.isClosed_orthogonal
  let _ : CompleteSpace D := hDc.completeSpace_coe
  have hClosed : IsClosed (LinearMap.range F.toLinearMap : Set D) :=
    hAnti.isClosed_range F.uniformContinuous
  let M := LinearMap.range F.toLinearMap
  let _ : CompleteSpace M := hClosed.completeSpace_coe
  have hIn : (⟨d, hd⟩ : D) ∈ Mᗮᗮ := by
    apply (Submodule.mem_orthogonal _ _).2
    intro u hu
    let a : H := u
    let b₀ := Wᗮ.starProjection a
    have hB₀ : b₀ ∈ B := by
      refine ⟨?_, Wᗮ.starProjection_apply_mem a⟩
      change Wᗮ.starProjection a ∈ K
      rw [Submodule.starProjection_orthogonal_val]
      exact sub_mem (hDK u.property) (hWK (W.starProjection_apply_mem a))
    let b : B := ⟨b₀, hB₀⟩
    have he := (Submodule.mem_orthogonal _ _).1 hu (F b) ⟨b, rfl⟩
    change ⟪D.starProjection b₀, a⟫_ℝ = 0 at he
    rw [D.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr u.property] at he
    have hf : ⟪b₀, a - b₀⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 (Wᗮ.sub_starProjection_mem_orthogonal a) b₀ hB₀.2
    rw [inner_sub_right, he, zero_sub, neg_eq_zero, inner_self_eq_zero] at hf
    have hWa : a ∈ W := by
      have hv := Wᗮ.sub_starProjection_mem_orthogonal a
      change (a - b₀) ∈ Wᗮᗮ at hv
      rwa [hf, sub_zero, Submodule.orthogonal_orthogonal] at hv
    exact (Submodule.mem_orthogonal _ _).1 hd0 a ⟨u.property, hWa⟩
  rw [Submodule.orthogonal_orthogonal] at hIn
  obtain ⟨b, hb⟩ : ∃ b, F b = (⟨d, hd⟩ : D) := hIn
  let a : H := b
  have hNorm' := hNorm b
  rw [hb] at hNorm'
  change ‖a‖ ^ 2 ≤ 13 * ‖d‖ ^ 2 at hNorm'
  have hdProj : D.starProjection a = d := congrArg (fun p : D => (p : H)) hb
  have hi : ⟪a, Wᗮ.starProjection d⟫_ℝ = ‖d‖ ^ 2 := by
    rw [← Wᗮ.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr b.property.2,
      ← Submodule.starProjection_eq_self_iff.mpr hd,
      ← D.inner_starProjection_left_eq_right, hdProj,
      Submodule.starProjection_eq_self_iff.mpr hd, real_inner_self_eq_norm_sq]
  have hh : ‖d‖ ^ 2 ≤ ‖a‖ * ‖Wᗮ.starProjection d‖ :=
    hi.ge.trans (real_inner_le_norm _ _)
  have hh2 := pow_le_pow_left₀ (sq_nonneg _) hh 2
  rw [mul_pow] at hh2
  have hm := mul_le_mul_of_nonneg_right hNorm' (sq_nonneg ‖Wᗮ.starProjection d‖)
  by_contra! h
  have hp : 0 < ‖d‖ ^ 2 := by nlinarith only [h, sq_nonneg ‖Wᗮ.starProjection d‖]
  have ht := mul_lt_mul_of_pos_right h hp
  nlinarith only [hh2, hm, ht]

theorem lower_projection_complement (D W : Submodule ℝ H)
    [D.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hDW : D ⊓ W = ⊥)
    (hAngle : ∀ g ∈ Dᗮ, ‖Wᗮ.starProjection g‖ ^ 2 ≤ (12 / 13 : ℝ) * ‖g‖ ^ 2)
    (d : H) (hd : d ∈ D) :
    ‖d‖ ^ 2 / 13 ≤ ‖Wᗮ.starProjection d‖ ^ 2 := by
  apply lower_projection_complement_in D W ⊤ le_top le_top (fun g hg => hAngle g hg.2) d hd
  rw [hDW, Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top


end Papers.LowTotalDegree.BCSHalting.EJProjectionReciprocity
