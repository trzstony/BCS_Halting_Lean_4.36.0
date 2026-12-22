module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Finite orthogonal-projection form of Kassabov's mass transport
inequality. This formulation supports finite character cylinder
decompositions without an infinite-dimensional spectral theorem. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovMassTransfer

open scoped BigOperators InnerProductSpace

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [Fintype J]

theorem bessel_submodules (Q : J → Submodule ℝ H) (W : Submodule ℝ H)
    [∀ i, (Q i).HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hOrth : ∀ i j, i ≠ j → Q i ≤ (Q j)ᗮ) (hW : ∀ i, Q i ≤ W) (v : H) :
    (∑ i, ‖(Q i).starProjection v‖ ^ 2) ≤ ‖W.starProjection v‖ ^ 2 := by
  classical
  let u (i : J) := (Q i).starProjection v
  let w := ∑ i, u i
  have hu (i : J) : u i ∈ Q i := (Q i).starProjection_apply_mem v
  have hw : w ∈ W := Submodule.sum_mem W (fun i _ => hW i (hu i))
  have hi (i : J) : ⟪u i, w⟫_ℝ = ‖u i‖ ^ 2 := by
    unfold w
    rw [inner_sum]
    rw [Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq _
    · intro j _ hji
      exact (Submodule.mem_orthogonal _ _).1 (hOrth j i hji (hu j)) _ (hu i)
    · exact fun h => (h (Finset.mem_univ i)).elim
  have hNorm : ‖w‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [show w = ∑ i, u i from rfl]
    rw [sum_inner]
    exact Finset.sum_congr rfl (fun i _ => hi i)
  have hv (i : J) : ⟪v, u i⟫_ℝ = ‖u i‖ ^ 2 := by
    have he := Submodule.starProjection_inner_eq_zero v (u i) (hu i)
    change ⟪v - u i, u i⟫_ℝ = 0 at he
    rwa [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at he
  have hPair : ⟪W.starProjection v, w⟫_ℝ = ‖w‖ ^ 2 := by
    rw [W.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw]
    rw [hNorm]
    unfold w
    rw [inner_sum]
    exact Finset.sum_congr rfl (fun i _ => hv i)
  have hn : ‖w‖ ≤ ‖W.starProjection v‖ := by
    by_contra! h
    have hs := real_inner_le_norm (W.starProjection v) w
    rw [hPair] at hs
    have hh := mul_lt_mul_of_pos_right h (lt_of_le_of_lt (norm_nonneg _) h)
    nlinarith only [hs, hh]
  change (∑ i, ‖u i‖ ^ 2) ≤ _
  rw [← hNorm]
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

theorem transport_mass (P Q : J → Submodule ℝ H) (W : Submodule ℝ H)
    [∀ i, (P i).HasOrthogonalProjection] [∀ i, (Q i).HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (U : J → H ≃ₗᵢ[ℝ] H)
    (hTransport : ∀ i, (P i).map (U i).toLinearEquiv.toLinearMap = Q i)
    (hOrth : ∀ i j, i ≠ j → Q i ≤ (Q j)ᗮ) (hW : ∀ i, Q i ≤ W) (v : H) (δ : ℝ)
    (hδ : 0 ≤ δ) (hMove : ∀ i, ‖U i v - v‖ ≤ δ) :
    Real.sqrt (∑ i, ‖(P i).starProjection v‖ ^ 2) ≤
      ‖W.starProjection v‖ + Real.sqrt (Fintype.card J) * δ := by
  let a : PiLp 2 (fun _ : J => H) := WithLp.toLp 2 (fun i => (Q i).starProjection (U i v))
  let b : PiLp 2 (fun _ : J => H) := WithLp.toLp 2 (fun i => (Q i).starProjection v)
  have ha (i : J) : a i = U i ((P i).starProjection v) := by
    change (Q i).starProjection (U i v) = _
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [← hTransport i]
      exact ⟨_, (P i).starProjection_apply_mem v, rfl⟩
    · intro w hw
      rw [← hTransport i] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      change ⟪U i v - U i ((P i).starProjection v), U i z⟫_ℝ = 0
      rw [← map_sub, LinearIsometryEquiv.inner_map_map]
      exact Submodule.starProjection_inner_eq_zero _ _ hz
  have hA : ‖a‖ = Real.sqrt (∑ i, ‖(P i).starProjection v‖ ^ 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp_rw [ha, LinearIsometryEquiv.norm_map]
  have hB : ‖b‖ ≤ ‖W.starProjection v‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2]
    exact bessel_submodules Q W hOrth hW v
  have hErr : ‖a - b‖ ≤ Real.sqrt (Fintype.card J) * δ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
    have h (i : J) : ‖(a - b) i‖ ^ 2 ≤ δ ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      change ‖(Q i).starProjection (U i v) - (Q i).starProjection v‖ ≤ _
      rw [← map_sub]
      exact ((Q i).norm_starProjection_apply_le _).trans (hMove i)
    calc
      _ ≤ ∑ _ : J, δ ^ 2 := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp [nsmul_eq_mul]
  rw [← hA]
  calc
    ‖a‖ = ‖a - b + b‖ := by rw [sub_add_cancel]
    _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [hErr, hB]

end Papers.LowTotalDegree.BCSHalting.EJKassabovMassTransfer
