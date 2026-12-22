module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRErgodicity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic

/-! The actual invariant sigma-algebra for a spatial probability-preserving
action. Its conditional expectation equals the subgroup-fixed projection
appearing in the §7 angle bound; there is no finite-atom assumption. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRInvariantSigma

open MeasureTheory Filter Set HilbertSubgroupProjection ProbabilityBLRAngle
open scoped MeasureTheory InnerProductSpace

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
variable {G : Type*} [Group G] (u : G →* Equiv.Perm X)

/-- The genuine sigma-algebra consisting of measurable sets which are
invariant almost everywhere under every member of the subgroup. -/
@[instance_reducible] def invariantSigma (H : Subgroup G) : MeasurableSpace X where
  MeasurableSet' s := MeasurableSet s ∧ ∀ g ∈ H, (u g) ⁻¹' s =ᵐ[μ] s
  measurableSet_empty := ⟨MeasurableSet.empty, fun g _ => by rw [Set.preimage_empty]⟩
  measurableSet_compl s hs :=
    ⟨hs.1.compl, fun g hg => by rw [Set.preimage_compl]; exact (hs.2 g hg).compl⟩
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion (fun i => (hf i).1), fun g hg => ?_⟩
    rw [Set.preimage_iUnion]
    exact EventuallyEqSet.countable_iUnion fun i => (hf i).2 g hg

theorem invariantSigma_le (H : Subgroup G) :
    invariantSigma μ u H ≤ ‹MeasurableSpace X› := fun _ h => h.1

theorem invariantSigma_anti {H K : Subgroup G} (hHK : H ≤ K) :
    invariantSigma μ u K ≤ invariantSigma μ u H :=
  fun _ h => ⟨h.1, fun g hg => h.2 g (hHK hg)⟩

variable (hu : ∀ g : G, MeasurePreserving (u g) μ μ)

/-- A fixed L² vector is a.e. invariant as a function, for every subgroup element. -/
theorem fixed_ae_comp (H : Subgroup G) {v : Lp ℝ 2 μ}
    (hv : v ∈ fixed (koopman μ u hu) H) (g : G) (hg : g ∈ H) :
    v ∘ u g =ᵐ[μ] v := by
  have hp := koopman_apply_ae μ u hu g⁻¹ v
  rw [hv _ (H.inv_mem hg), inv_inv] at hp
  exact hp.symm

/-- Measurability in the actual invariant sigma-algebra implies a.e.
invariance; rational sublevel sets suffice for this implication. -/
theorem measurable_ae_comp (H : Subgroup G) {f : X → ℝ}
    (hf : Measurable[invariantSigma μ u H] f) (g : G) (hg : g ∈ H) :
    f ∘ u g =ᵐ[μ] f := by
  have hc (q : ℚ) : ∀ᵐ x ∂μ, f (u g x) < (q : ℝ) ↔ f x < (q : ℝ) := by
    have hs : MeasurableSet[invariantSigma μ u H] (f ⁻¹' Iio (q : ℝ)) :=
      hf measurableSet_Iio
    exact hs.2 g hg
  filter_upwards [ae_all_iff.mpr hc] with x hx
  change f (u g x) = f x
  apply le_antisymm
  · by_contra! h
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
    exact (not_lt_of_gt hq₂) ((hx q).mpr hq₁)
  · by_contra! h
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
    exact (not_lt_of_gt hq₂) ((hx q).mp hq₁)

/-- The actual fixed subspace equals L² over the invariant sigma-algebra. -/
theorem fixed_eq_lpMeas (H : Subgroup G) :
    fixed (koopman μ u hu) H = lpMeas ℝ ℝ (invariantSigma μ u H) 2 μ := by
  apply le_antisymm
  · intro v hv
    let w := (Lp.aestronglyMeasurable v).mk v
    have hw : v =ᵐ[μ] w := (Lp.aestronglyMeasurable v).ae_eq_mk
    have hwMeas : Measurable w := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
    have hwInv : Measurable[invariantSigma μ u H] w := by
      intro s hs
      refine ⟨hwMeas hs, fun g hg => ?_⟩
      have hae := (((hu g).quasiMeasurePreserving.ae_eq_comp hw).symm.trans
        (fixed_ae_comp μ u hu H hv g hg)).trans hw
      refine (hae.mono fun x hx => ?_).set_eq
      simp only [Set.mem_preimage, Function.comp_apply] at hx ⊢
      rw [hx]
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨w, hwInv.stronglyMeasurable, hw⟩
  · intro v hv g hg
    obtain ⟨w, hwMeas, hw⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hv
    apply Lp.ext
    refine (koopman_apply_ae μ u hu g v).trans ?_
    exact ((hu g⁻¹).quasiMeasurePreserving.ae_eq_comp hw).trans
      ((measurable_ae_comp μ u H hwMeas.measurable g⁻¹ (H.inv_mem hg)).trans hw.symm)

/-- The conditional expectation in Mathlib is the very same projection as
the one in the generic subgroup angle theorem. -/
theorem expectation_eq_condExpL2 (H : Subgroup G) (v : Lp ℝ 2 μ) :
    expectation (koopman μ u hu) H v =
      (condExpL2 ℝ ℝ (invariantSigma_le μ u H) v : Lp ℝ 2 μ) := by
  let M := lpMeas ℝ ℝ (invariantSigma μ u H) 2 μ
  let F := fixed (koopman μ u hu) H
  have hFM : F = M := fixed_eq_lpMeas μ u hu H
  have : Fact (invariantSigma μ u H ≤ ‹MeasurableSpace X›) := ⟨invariantSigma_le μ u H⟩
  change F.starProjection v = M.starProjection v
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hFM]
    exact M.starProjection_apply_mem v
  · intro w hw
    rw [hFM] at hw
    exact M.starProjection_inner_eq_zero _ _ hw

variable [IsProbabilityMeasure μ]

/-- Conditional mean on the subgroup invariants, as a real random variable. -/
def mean (H : Subgroup G) (f : X → ℝ) : X → ℝ :=
  μ[f | invariantSigma μ u H]

/-- Equal integrals against all invariant events characterize the projection. -/
theorem mean_eq_expectation_ae (H : Subgroup G) {f : X → ℝ} (hf : MemLp f 2 μ) :
    mean μ u H f =ᵐ[μ] expectation (koopman μ u hu) H (hf.toLp f) := by
  rw [expectation_eq_condExpL2 μ u hu H]
  exact (hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) (invariantSigma_le μ u H)).symm

omit [IsProbabilityMeasure μ] in
/-- The conditional mean has an actual invariant-measurable representative.
Here it is the representative furnished by Mathlib itself. -/
theorem mean_measurable (H : Subgroup G) (f : X → ℝ) :
    Measurable[invariantSigma μ u H] (mean μ u H f) :=
  (stronglyMeasurable_condExp (μ := μ) (m := invariantSigma μ u H) (f := f)).measurable

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRInvariantSigma
