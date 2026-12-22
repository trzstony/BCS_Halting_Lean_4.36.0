module

public import Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The two local codistance inequalities used at an A₂ vertex
(Ershov–Jaikin-Zapirain, Claim 5.6), in unnormalized squared-norm form.
The second one weighs only the component perpendicular to the
central root group. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJVertexCodistance

open HilbertSubgroupProjection
open scoped InnerProductSpace

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)

omit [InnerProductSpace ℝ H] in
private theorem norm_sq_add_le_two (a b : H) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (a + b)) (norm_add_le a b) 2
  nlinarith only [h, sq_nonneg (‖a‖ - ‖b‖)]

variable [CompleteSpace H]

/-- On central-fixed vectors, the two edge fixed spaces are orthogonal
modulo the common vertex fixed space. -/
theorem central_fixed_inner_eq_zero (X Y Z : Subgroup G)
    (hZ : Z ≤ X ⊔ Y) (hX : X ≤ Subgroup.normalizer ((Y ⊔ Z : Subgroup G) : Set G))
    (u v : H) (hu : u ∈ fixed U (X ⊔ Z)) (hv : v ∈ fixed U (Y ⊔ Z))
    (hu0 : u ∈ (fixed U (X ⊔ Y))ᗮ) :
    ⟪u, v⟫_ℝ = 0 := by
  have he : (Y ⊔ Z) ⊔ X = X ⊔ Y := by
    apply le_antisymm
    · exact sup_le (sup_le le_sup_right hZ) le_sup_left
    · exact sup_le le_sup_right (le_sup_left.trans le_sup_left)
  have hu1 : u ∈ (fixed U ((Y ⊔ Z) ⊔ X))ᗮ := by rwa [he]
  have hPX := projected_orthogonal_of_normalizes U (Y ⊔ Z) X hX u hu1
  have hPX0 : expectation U (Y ⊔ Z) u = 0 := by
    have hx : expectation U (Y ⊔ Z) u ∈ fixed U X := by
      have huX : u ∈ fixed U X := fixed_anti U le_sup_left hu
      intro g hg
      change U g (expectation U (Y ⊔ Z) u) = _
      rw [expectation_normalizer U _ g (hX hg), huX g hg]
    have hm : expectation U (Y ⊔ Z) u ∈ fixed U X ⊓ (fixed U X)ᗮ := ⟨hx, hPX⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hm
  have hi := Submodule.starProjection_inner_eq_zero u v hv
  change ⟪u - expectation U (Y ⊔ Z) u, v⟫_ℝ = 0 at hi
  simpa [hPX0] using hi

/-- The squared norm of the sum of the four incident fixed vectors is
at most twice the sum of their squared norms. -/
theorem four_edge_bound (X Y Z : Subgroup G)
    (hZ : Z ≤ X ⊔ Y) (hX : X ≤ Subgroup.normalizer ((Y ⊔ Z : Subgroup G) : Set G))
    (hNormX : X ≤ Subgroup.normalizer (Z : Set G))
    (hNormY : Y ≤ Subgroup.normalizer (Z : Set G))
    (a b c d : H)
    (ha : a ∈ fixed U (X ⊔ Z)) (hb : b ∈ fixed U (Y ⊔ Z))
    (hc : c ∈ fixed U X) (hd : d ∈ fixed U Y)
    (ha0 : a ∈ (fixed U (X ⊔ Y))ᗮ) (hc0 : c ∈ (fixed U (X ⊔ Y))ᗮ) :
    ‖a + b + c + d‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  let W := fixed U Z
  let pc := expectation U Z c
  let pd := expectation U Z d
  have hpcX : pc ∈ fixed U X := by
    intro g hg
    change U g (expectation U Z c) = _
    rw [expectation_normalizer U _ g (hNormX hg), hc g hg]
  have hpdY : pd ∈ fixed U Y := by
    intro g hg
    change U g (expectation U Z d) = _
    rw [expectation_normalizer U _ g (hNormY hg), hd g hg]
  have hpcW : pc ∈ W := W.starProjection_apply_mem c
  have hpdW : pd ∈ W := W.starProjection_apply_mem d
  have hpc0 : pc ∈ (fixed U (X ⊔ Y))ᗮ := by
    apply (Submodule.mem_orthogonal _ _).2
    intro w hw
    change ⟪w, W.starProjection c⟫_ℝ = 0
    rw [← W.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (fixed_anti U hZ hw)]
    exact (Submodule.mem_orthogonal _ _).1 hc0 _ hw
  have hi : ⟪a + pc, b + pd⟫_ℝ = 0 := by
    apply central_fixed_inner_eq_zero U X Y Z hZ hX
    · exact add_mem ha (by rw [fixed_sup]; exact ⟨hpcX, hpcW⟩)
    · exact add_mem hb (by rw [fixed_sup]; exact ⟨hpdY, hpdW⟩)
    · exact add_mem ha0 hpc0
  have hA : a + pc + (b + pd) ∈ W :=
    add_mem (add_mem (fixed_anti U le_sup_right ha) hpcW)
      (add_mem (fixed_anti U le_sup_right hb) hpdW)
  have hB : c - pc + (d - pd) ∈ Wᗮ :=
    add_mem (W.sub_starProjection_mem_orthogonal c) (W.sub_starProjection_mem_orthogonal d)
  have he : a + b + c + d = (a + pc + (b + pd)) + (c - pc + (d - pd)) := by abel
  rw [he, norm_add_sq_real, (Submodule.mem_orthogonal _ _).1 hB _ hA,
    norm_add_sq_real (a + pc) (b + pd), hi]
  have hcSplit := Submodule.norm_sq_eq_add_norm_sq_starProjection c W
  have hdSplit := Submodule.norm_sq_eq_add_norm_sq_starProjection d W
  rw [Submodule.starProjection_orthogonal_val] at hcSplit hdSplit
  change ‖c‖ ^ 2 = ‖pc‖ ^ 2 + ‖c - pc‖ ^ 2 at hcSplit
  change ‖d‖ ^ 2 = ‖pd‖ ^ 2 + ‖d - pd‖ ^ 2 at hdSplit
  linarith only [norm_sq_add_le_two a pc, norm_sq_add_le_two b pd,
    norm_sq_add_le_two (c - pc) (d - pd), hcSplit, hdSplit]

/-- The stronger squared norm bound on the part perpendicular to Z
from the characteristic-two angle. -/
theorem two_edge_bound (Y : Subgroup G) (a b : H)
    (hb : b ∈ fixed U Y)
    (ha : 2 * ‖expectation U Y a‖ ^ 2 ≤ ‖a‖ ^ 2) :
    ‖a + b‖ ^ 2 ≤ (1 + 1 / Real.sqrt 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hP : ‖expectation U Y a‖ ≤ ‖a‖ / Real.sqrt 2 := by
    rw [le_div_iff₀ hpos]
    by_contra! h
    have h' := pow_lt_pow_left₀ h (norm_nonneg a) (by decide : 2 ≠ 0)
    rw [mul_pow, hs] at h'
    linarith
  have hi : ⟪a, b⟫_ℝ = ⟪expectation U Y a, b⟫_ℝ := by
    have he := Submodule.starProjection_inner_eq_zero a b hb
    change ⟪a - expectation U Y a, b⟫_ℝ = 0 at he
    rw [inner_sub_left, sub_eq_zero] at he
    exact he
  rw [norm_add_sq_real, hi]
  have hh := (real_inner_le_norm (expectation U Y a) b).trans
    (mul_le_mul_of_nonneg_right hP (norm_nonneg b))
  have he := sq_nonneg (‖a‖ - ‖b‖)
  have hh' := mul_le_mul_of_nonneg_right
    (show 2 * ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 by nlinarith only [he])
    (inv_nonneg.mpr hpos.le)
  simp only [div_eq_mul_inv, one_mul] at hh ⊢
  linarith only [hh, hh']

end Papers.LowTotalDegree.BCSHalting.EJVertexCodistance
