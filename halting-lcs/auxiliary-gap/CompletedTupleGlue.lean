import FiniteTupleGap
import Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
import Papers.LowTotalDegree.BCSHalting.HilbertFixedProjection
import Mathlib.Tactic

/-! Dense-to-completed Step 3. Both encoder comparisons are needed:
the lower bound controls the H residual, and the upper bound proves
that the fixed space is the *whole* joint commutant. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000

namespace HaltingLCS.AuxiliaryGap.CompletedTupleGlue

open Papers.LowTotalDegree.BCSHalting
open HilbertFixedProjection
open scoped Topology BigOperators

noncomputable section

variable {L G S R α : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
variable [Group G] [Fintype S] [Fintype R]
variable (A : S → L ≃ₗᵢ[ℂ] L) (K : R → L ≃ₗᵢ[ℂ] L)
variable (T : R → α → L ≃ₗᵢ[ℂ] L)
variable (π : G →* L ≃ₗᵢ[ℂ] L) (H : Subgroup G)

abbrev tuple : S ⊕ R → L ≃ₗᵢ[ℂ] L := Sum.elim A K
abbrev auxFixed := fixedSubspace (fun s => (A s).toLinearIsometry)
abbrev groupFixed := HilbertSubgroupProjection.fixed π H

abbrev jointFixed : Submodule ℂ L := auxFixed A ⊓ groupFixed π H

abbrev tupleFixed : Submodule ℂ L :=
  fixedSubspace (fun j => (tuple A K j).toLinearIsometry)

def tupleEnergy (x : L) : ℝ := ∑ j, ‖tuple A K j x - x‖ ^ 2
def auxEnergy (x : L) : ℝ := ∑ j, ‖A j x - x‖ ^ 2

theorem auxEnergy_le (x : L) : auxEnergy A x ≤ tupleEnergy A K x := by
  unfold auxEnergy tupleEnergy
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem auxEnergy_continuous : Continuous (auxEnergy A) :=
  continuous_finsetSum _ (fun s _ => ((A s).continuous.sub continuous_id).norm.pow 2)

theorem tupleEnergy_continuous : Continuous (tupleEnergy A K) :=
  continuous_finsetSum _ (fun s _ => ((tuple A K s).continuous.sub continuous_id).norm.pow 2)

instance : (jointFixed A π H).HasOrthogonalProjection := by
  let _ : CompleteSpace (jointFixed A π H) :=
    ((fixedSubspace_isClosed _).inter (HilbertSubgroupProjection.fixed_isClosed π H)).completeSpace_coe
  infer_instance

variable (core : Set L) (Y : core → L) (cA cH : ℝ)
variable (hcA : 0 ≤ cA) (hcH : 0 ≤ cH) (hDense : Dense core)
variable (hYFixed : ∀ x, Y x ∈ auxFixed A)
variable (hA : ∀ x : core, ‖(x : L) - Y x‖ ≤ cA * Real.sqrt (auxEnergy A x))
variable (hLower : ∀ (x : core) r a, ‖T r a (Y x) - Y x‖ ≤ 2 * ‖K r (Y x) - Y x‖)
variable (hUpper : ∀ (x : core) r, ∃ a, ‖K r (Y x) - Y x‖ ≤ ‖T r a (Y x) - Y x‖)
variable (hRootH : ∀ x ∈ groupFixed π H, ∀ r a, T r a x = x)
variable (hCov : ∀ s x, A s (HilbertSubgroupProjection.expectation π H x) =
  HilbertSubgroupProjection.expectation π H (A s x))
variable (hH : ∀ x δ, 0 ≤ δ → (∀ r a, ‖T r a x - x‖ ≤ δ) →
  ‖x - HilbertSubgroupProjection.expectation π H x‖ ≤ cH * δ)

include hcA hYFixed hA hLower hCov hH in
theorem dense_joint_gap (x : core) :
    ‖(x : L) - (jointFixed A π H).starProjection x‖ ^ 2 ≤
      (cA + 2 * cH * (1 + 2 * cA)) ^ 2 * tupleEnergy A K x := by
  let z := HilbertSubgroupProjection.expectation π H (Y x)
  have hz : z ∈ jointFixed A π H := by
    refine ⟨(mem_fixedSubspace_iff _ z).mpr ?_, (groupFixed π H).starProjection_apply_mem _⟩
    intro s
    change A s (HilbertSubgroupProjection.expectation π H (Y x)) = z
    have hs : A s (Y x) = Y x := (mem_fixedSubspace_iff _ _).mp (hYFixed x) s
    rw [hCov, hs]
  have hy : ‖(x : L) - Y x‖ ≤ cA * Real.sqrt (tupleEnergy A K x) :=
    (hA x).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (auxEnergy_le A K x)) hcA)
  have hgap := HaltingLCS.CenterWalk.finite_tuple_gap (tuple A K)
    (fun ra : R × α => T ra.1 ra.2) (fun ra => Sum.inr ra.1) (x : L) (Y x) z
    cA cH hcA hy (fun ra => hLower x ra.1 ra.2)
    (fun δ hδ hT => hH (Y x) δ hδ (fun r a => hT (r,a)))
  have hdist : ‖(x : L) - (jointFixed A π H).starProjection x‖ ≤ ‖(x : L) - z‖ := by
    rw [Submodule.starProjection_minimal]
    have hb : BddBelow (Set.range (fun y : jointFixed A π H => ‖(x : L) - (y : L)‖)) :=
      ⟨0, fun _ h => by obtain ⟨y,rfl⟩ := h; exact norm_nonneg _⟩
    exact ciInf_le hb ⟨z,hz⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) hdist 2).trans hgap

include hcA hDense hYFixed hA hLower hCov hH in
theorem joint_gap (x : L) :
    ‖x - (jointFixed A π H).starProjection x‖ ^ 2 ≤
      (cA + 2 * cH * (1 + 2 * cA)) ^ 2 * tupleEnergy A K x := by
  have hc : IsClosed {x : L | ‖x - (jointFixed A π H).starProjection x‖ ^ 2 ≤
      (cA + 2 * cH * (1 + 2 * cA)) ^ 2 * tupleEnergy A K x} :=
    isClosed_le ((continuous_id.sub (jointFixed A π H).starProjection.continuous).norm.pow 2)
      (continuous_const.mul (tupleEnergy_continuous A K))
  exact closure_minimal (fun x hx => dense_joint_gap A K T π H core Y cA cH hcA
    hYFixed hA hLower hCov hH ⟨x,hx⟩) hc (hDense x)

theorem aux_energy_near_fixed (v x : L) (hx : x ∈ auxFixed A) :
    Real.sqrt (auxEnergy A v) ≤ 2 * Real.sqrt (Fintype.card S : ℝ) * ‖v - x‖ := by
  have he : auxEnergy A v ≤ (Fintype.card S : ℝ) * (2 * ‖v - x‖) ^ 2 := by
    unfold auxEnergy
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s _
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have h := HaltingLCS.CenterWalk.change_vector (A s) x v
    have hF : A s x = x := (mem_fixedSubspace_iff _ x).mp hx s
    rwa [hF, sub_self, norm_zero, zero_add, norm_sub_rev x v] at h
  have hb := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hb
  convert hb using 1; ring

include hcA hDense hA hUpper hRootH in
theorem joint_le_tuple : jointFixed A π H ≤ tupleFixed A K := by
  intro x hx
  apply (mem_fixedSubspace_iff _ x).mpr
  intro j
  cases j with
  | inl s => exact (mem_fixedSubspace_iff _ x).mp hx.1 s
  | inr r =>
    change K r x = x
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    by_contra! hPos
    let d := ‖K r x - x‖
    let C := 1 + 2 * cA * Real.sqrt (Fintype.card S : ℝ)
    have hC : 0 < C := by dsimp [C]; positivity
    have hδ : 0 < d / (8 * C) := div_pos hPos (by positivity)
    obtain ⟨v,hv,hNear⟩ := Metric.mem_closure_iff.mp (hDense x) _ hδ
    let v' : core := ⟨v,hv⟩
    have hNear' : ‖(v' : L) - x‖ < d / (8 * C) := by
      simpa only [dist_eq_norm, norm_sub_rev x v] using hNear
    have ht₀ := dist_triangle (Y v') (v' : L) x
    simp only [dist_eq_norm, norm_sub_rev (Y v') (v' : L)] at ht₀
    have ht₁ := mul_le_mul_of_nonneg_left (aux_energy_near_fixed A v' x hx.1) hcA
    have hY : ‖Y v' - x‖ ≤ C * ‖(v' : L) - x‖ := by
      dsimp [C]
      nlinarith only [ht₀, ht₁, hA v']
    obtain ⟨a, ha⟩ := hUpper v' r
    have ht := HaltingLCS.CenterWalk.change_vector (T r a) x (Y v')
    rw [hRootH x hx.2 r a, sub_self, norm_zero, zero_add, norm_sub_rev x (Y v')] at ht
    have hk := HaltingLCS.CenterWalk.change_vector (K r) (Y v') x
    have hd : d ≤ 4 * (C * ‖(v' : L) - x‖) := by
      linarith only [hk, ht, ha, hY]
    have hh := (lt_div_iff₀ (show 0 < 8 * C by positivity)).mp hNear'
    linarith only [hd, hh, hPos]

include hcA hDense hYFixed hA hLower hUpper hRootH hCov hH in
theorem tupleFixed_exact : tupleFixed A K = jointFixed A π H := by
  apply le_antisymm _ (joint_le_tuple A K T π H core Y cA hcA hDense hA hUpper hRootH)
  intro x hx
  have hF := (mem_fixedSubspace_iff _ x).mp hx
  have hE : tupleEnergy A K x = 0 := by
    unfold tupleEnergy
    simp_rw [show ∀ j, tuple A K j x = x from hF, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero]
  have h := joint_gap A K T π H core Y cA cH hcA hDense hYFixed hA hLower hCov hH x
  rw [hE, mul_zero] at h
  have hn : ‖x - (jointFixed A π H).starProjection x‖ ≤ 0 :=
    (sq_le_sq₀ (norm_nonneg _) le_rfl).mp (by simpa only [zero_pow (by decide : 2 ≠ 0)] using h)
  have hh := sub_eq_zero.mp (norm_le_zero_iff.mp hn)
  rw [hh]
  exact (jointFixed A π H).starProjection_apply_mem _

end

end HaltingLCS.AuxiliaryGap.CompletedTupleGlue
