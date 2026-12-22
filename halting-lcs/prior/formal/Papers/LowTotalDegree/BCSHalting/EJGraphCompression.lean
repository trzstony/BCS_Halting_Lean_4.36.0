module

public import Papers.LowTotalDegree.BCSHalting.EJGraphSix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Inverting the compressed octahedral Laplacian on any closed
subspace of mean-zero functions. On mean-zero functions it is
5 times identity plus the opposite-vertex permutation. The
Neumann argument works for arbitrary complete Hilbert spaces. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJGraphCompression

open EJGraphSix
open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Fields (H : Type*) := PiLp 2 (fun _ : Vert => H)

def flipLinear : Fields H →ₗ[ℝ] Fields H where
  toFun f := WithLp.toLp 2 (fun i => (WithLp.ofLp f) (opposite i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flipLinear_norm (x : Fields H) : ‖flipLinear x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  change (∑ i, ‖(WithLp.ofLp x) (opposite i)‖ ^ 2) = ∑ i, ‖(WithLp.ofLp x) i‖ ^ 2
  simp [Fin.sum_univ_succ, opposite]
  ring


def flip : Fields H →L[ℝ] Fields H :=
  flipLinear.mkContinuous 1 (fun x => by rw [flipLinear_norm, one_mul])

theorem flip_norm (x : Fields H) : ‖flip x‖ = ‖x‖ := flipLinear_norm x

variable (N : Submodule ℝ (Fields H)) [CompleteSpace N]

def cornerFlip : N →L[ℝ] N := N.orthogonalProjectionOnto ∘L flip ∘L N.subtypeL

set_option maxHeartbeats 600000 in
-- The projection norm bound elaborates through the nested PiLp and submodule types.
theorem cornerFlip_norm : ‖cornerFlip N‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖N.orthogonalProjectionOnto (flip (x : Fields H))‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact (N.norm_orthogonalProjectionOnto_apply_le (flip (x : Fields H))).trans
    (le_of_eq (flip_norm (x : Fields H)))

def compressed : N →L[ℝ] N := (5 : ℝ) • ContinuousLinearMap.id ℝ N + cornerFlip N

theorem compressed_surjective : Function.Surjective (compressed N) := by
  let T := (-1 / 5 : ℝ) • cornerFlip N
  have hT : ‖T‖ < 1 := by
    unfold T
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num : (-1 / 5 : ℝ) < 0)]
    linarith only [cornerFlip_norm N]
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hT
  have hComp : compressed N = (5 : ℝ) • (1 - T) := by
    unfold compressed T
    change (5 : ℝ) • (1 : N →L[ℝ] N) + cornerFlip N = _
    module
  intro x
  refine ⟨(↑(u⁻¹) : N →L[ℝ] N) ((1 / 5 : ℝ) • x), ?_⟩
  rw [hComp, ← hu]
  change (5 : ℝ) • (((u : N →L[ℝ] N) * ↑(u⁻¹)) ((1 / 5 : ℝ) • x)) = x
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  change (5 : ℝ) • ((1 / 5 : ℝ) • x) = x
  rw [smul_smul]
  norm_num

theorem energy_eq_inner_compressed (g : N) (hMean : ∑ i, (WithLp.ofLp (g : Fields H)) i = 0) :
    energy (WithLp.ofLp (g : Fields H)) = ⟪g, compressed N g⟫_ℝ := by
  let v := (g : Fields H)
  let f := WithLp.ofLp v
  have he : laplacian f = WithLp.ofLp ((5 : ℝ) • v + flip v) := by
    funext i
    rw [laplacian_apply, hMean, sub_zero]
    rfl
  have hc : ((compressed N g : N) : Fields H) = N.starProjection ((5 : ℝ) • v + flip v) := by
    rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr g.property]
    rfl
  rw [energy_eq_laplacian, he]
  change ⟪v, (5 : ℝ) • v + flip v⟫_ℝ = ⟪v, ((compressed N g : N) : Fields H)⟫_ℝ
  rw [hc, ← N.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr g.property]

/-- Spectral part of EJ Claim 5.7(b), in scale-free form. -/
theorem energy_of_preimage_le (g x : N)
    (hMean : ∑ i, (WithLp.ofLp (g : Fields H)) i = 0) (hg : compressed N g = x) :
    energy (WithLp.ofLp (g : Fields H)) ≤ ‖x‖ ^ 2 / 4 := by
  have hE := energy_eq_inner_compressed N g hMean
  rw [hg] at hE
  have hLower := energy_zero_mean (WithLp.ofLp (g : Fields H)) hMean
  rw [← PiLp.norm_sq_eq_of_L2] at hLower
  change 4 * ‖g‖ ^ 2 ≤ _ at hLower
  have hUpper : energy (WithLp.ofLp (g : Fields H)) ≤ ‖g‖ * ‖x‖ :=
    hE.le.trans (real_inner_le_norm _ _)
  by_cases h0 : ‖g‖ = 0
  · rw [h0, zero_mul] at hUpper
    exact hUpper.trans (by positivity)
  have hG : ‖g‖ ≤ ‖x‖ / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    by_contra! hh
    have hm := mul_lt_mul_of_pos_left hh (lt_of_le_of_ne (norm_nonneg g) (Ne.symm h0))
    nlinarith only [hm, hLower, hUpper]
  exact hUpper.trans (by nlinarith only [mul_le_mul_of_nonneg_right hG (norm_nonneg x)])

end Papers.LowTotalDegree.BCSHalting.EJGraphCompression
