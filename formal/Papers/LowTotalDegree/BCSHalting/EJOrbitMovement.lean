module

public import Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! The sharp √2 conversion from distance to an invariant subspace
to orbit movement, with strict margin as used by EJ Lemma 3.1. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJOrbitMovement

open HilbertSubgroupProjection Set
open scoped InnerProductSpace

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

theorem orbit_moves (U : G →* H ≃ₗᵢ[ℝ] H) (P : Subgroup G) (v : H) (δ : ℝ)
    (_hδ : 0 ≤ δ) (hv : v ∈ (fixed U P)ᗮ) (hpos : δ ^ 2 / 2 < ‖v‖ ^ 2) :
    ∃ g ∈ P, δ ≤ ‖U g v - v‖ := by
  by_contra! h
  let S := range (fun g : P => U g.val v)
  let C := closure (convexHull ℝ S)
  let μ := ‖v‖ ^ 2 - δ ^ 2 / 2
  have hconv : Convex ℝ C := (convex_convexHull ℝ S).closure
  have hS : S ⊆ C := (subset_convexHull ℝ S).trans subset_closure
  have hHalf : C ⊆ {w | μ ≤ ⟪v, w⟫_ℝ} := by
    let L : H →L[ℝ] ℝ := innerSL ℝ v
    change C ⊆ L ⁻¹' Ici μ
    apply closure_minimal _ (isClosed_Ici.preimage L.continuous)
    apply convexHull_min _ ((convex_Ici μ).linear_preimage L.toLinearMap)
    rintro _ ⟨g, rfl⟩
    have hb := h g.val g.property
    have hb' := pow_lt_pow_left₀ hb (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [norm_sub_sq_real, (U g.val).norm_map, real_inner_comm] at hb'
    change μ ≤ ⟪v, U g.val v⟫_ℝ
    dsimp [μ]
    linarith only [hb']
  have hstable (g : P) : MapsTo (U g.val) C C := by
    have hpre : Convex ℝ ((U g.val) ⁻¹' C) :=
      hconv.is_linear_preimage (U g.val).toLinearEquiv.toLinearMap.isLinear
    have hSpre : S ⊆ (U g.val) ⁻¹' C := by
      rintro _ ⟨a, rfl⟩
      change U g.val (U a.val v) ∈ C
      rw [← act_mul]
      exact hS (mem_range_self (g * a))
    exact closure_minimal (convexHull_min hSpre hpre)
      (isClosed_closure.preimage (U g.val).continuous)
  obtain ⟨w, hw, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (show C.Nonempty from ⟨_, hS (mem_range_self (1 : P))⟩)
    (show IsComplete C from isClosed_closure.isComplete) hconv (0 : H)
  have hFix : w ∈ fixed U P := by
    intro g hg
    have hnorm : ‖U g w‖ = ‖w‖ := (U g).norm_map w
    have hUg := hstable ⟨g, hg⟩ hw
    have hmid : (1 / 2 : ℝ) • (w + U g w) ∈ C := by
      rw [smul_add]
      exact hconv hw hUg (by norm_num) (by norm_num) (by norm_num)
    have hle : ‖w‖ ≤ ‖(1 / 2 : ℝ) • (w + U g w)‖ := by
      have hh := ciInf_le (show BddBelow (range (fun y : C => ‖(0 : H) - (y : H)‖)) from
        ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩) (⟨_, hmid⟩ : C)
      rw [← hmin] at hh
      simpa only [zero_sub, norm_neg] using hh
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))] at hle
    apply (eq_of_norm_eq_of_norm_add_eq hnorm.symm ?_).symm
    rw [hnorm]
    linarith [norm_add_le w (U g w)]
  have hi := (Submodule.mem_orthogonal _ _).1 hv w hFix
  have hwμ : μ ≤ ⟪v, w⟫_ℝ := hHalf hw
  rw [real_inner_comm, hi] at hwμ
  dsimp [μ] at hwμ
  linarith only [hpos, hwμ]

theorem vertex_from_distance (U : G →* H ≃ₗᵢ[ℝ] H) (P : Subgroup G) (v : H)
    (hP : ‖v‖ ^ 2 / 13 ≤ ‖(fixed U P)ᗮ.starProjection v‖ ^ 2) :
    ∃ g ∈ P, (3 / 8 : ℝ) * ‖v‖ ≤ ‖U g v - v‖ := by
  by_cases hv : v = 0
  · exact ⟨1, P.one_mem, by simp [hv]⟩
  let w := (fixed U P)ᗮ.starProjection v
  have hw : w ∈ (fixed U P)ᗮ := (fixed U P)ᗮ.starProjection_apply_mem v
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hPos : ((3 / 8 : ℝ) * ‖v‖) ^ 2 / 2 < ‖w‖ ^ 2 := by
    have hm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv'
    change ‖v‖ ^ 2 / 13 ≤ ‖w‖ ^ 2 at hP
    nlinarith only [hP, hm]
  obtain ⟨g, hg, hm⟩ := orbit_moves U P w _ (by positivity) hw hPos
  refine ⟨g, hg, hm.trans_eq ?_⟩
  have hFix : expectation U P v ∈ fixed U P := (fixed U P).starProjection_apply_mem v
  change ‖U g ((fixed U P)ᗮ.starProjection v) - (fixed U P)ᗮ.starProjection v‖ = _
  rw [Submodule.starProjection_orthogonal_val, map_sub]
  change ‖U g v - U g (expectation U P v) - (v - expectation U P v)‖ = _
  rw [hFix g hg, sub_sub_sub_cancel_right]

end Papers.LowTotalDegree.BCSHalting.EJOrbitMovement
