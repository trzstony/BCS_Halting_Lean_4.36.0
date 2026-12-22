module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMaskedSigns
public import Papers.LowTotalDegree.BCSHalting.EJPOneProjection
public import Papers.LowTotalDegree.BCSHalting.TracialPOneSignRounding
import Mathlib.Tactic

/-! The fixed rank-only subgroup displacement bound transferred from
complex to real L² of the original spatial p.m.p. action. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRRealColumnProjection

open MeasureTheory Filter ProbabilityBLRAngle HilbertSubgroupProjection
open EJPOneProjection EJOrbitMovement EJPrecisionBounds MatrixSOSKazhdanInputs
open TracialPOneSignRounding
open scoped MeasureTheory

variable {X : Type} [MeasurableSpace X] (μ : Measure X)

/-- Pullback along a measure-preserving transformation is a linear isometry on L². -/
def complexPullback (f : X → X) (hf : MeasurePreserving f μ μ) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap :=
    { Lp.compMeasurePreserving f hf with
      map_smul' := fun r v => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving (r • v) hf,
          Lp.coeFn_smul r (Lp.compMeasurePreserving f hf v),
          Lp.coeFn_compMeasurePreserving v hf,
          hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul r v)]
          with x h1 h2 h3 h4
        exact h1.trans (h4.trans ((congrArg (r • ·) h3).symm.trans h2.symm)) }
  norm_map' := fun v => Lp.norm_compMeasurePreserving v hf

/-- A measure-preserving permutation whose inverse preserves measure induces
a surjective isometry. -/
def complexPullbackEquiv (f : X ≃ X) (hf : MeasurePreserving f μ μ)
    (hInv : MeasurePreserving f.symm μ μ) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (complexPullback μ f hf) (fun v => by
    refine ⟨Lp.compMeasurePreserving f.symm hInv v, ?_⟩
    change Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving f.symm hInv v) = v
    rw [← Lp.compMeasurePreserving_comp_apply v hInv hf]
    have hId : ((f.symm : X → X) ∘ (f : X → X)) = id :=
      funext f.symm_apply_apply
    simp [hId])

/-- The inverse complexPullbacks form the actual left Koopman action. -/
def complexKoopman {G : Type*} [Group G] (u : G →* Equiv.Perm X)
    (hu : ∀ g, MeasurePreserving (u g) μ μ) : G →* Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun g := complexPullbackEquiv μ (u g⁻¹) (hu g⁻¹) (by
    simpa only [map_inv, Equiv.Perm.inv_def, Equiv.symm_symm] using hu g)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    change Lp.compMeasurePreserving (u (1 : G)⁻¹) (hu _) v = v
    simp only [inv_one, map_one, Equiv.Perm.one_def]
    exact Lp.compMeasurePreserving_id_apply v
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro v
    change Lp.compMeasurePreserving (u (g*h)⁻¹) (hu _) v =
      Lp.compMeasurePreserving (u g⁻¹) (hu _) (Lp.compMeasurePreserving (u h⁻¹) (hu _) v)
    rw [← Lp.compMeasurePreserving_comp_apply]
    have hh : ((u (g * h)⁻¹ : Equiv.Perm X) : X → X) =
        ((u h⁻¹ : Equiv.Perm X) : X → X) ∘ ((u g⁻¹ : Equiv.Perm X) : X → X) := by
      simp [mul_inv_rev, Equiv.Perm.mul_def]
    simp only [hh]

/-- The action on equivalence classes is the inverse complexPullback from the manuscript. -/
theorem complexKoopman_apply_ae {G : Type*} [Group G] (u : G →* Equiv.Perm X)
    (hu : ∀ g, MeasurePreserving (u g) μ μ) (g : G) (v : Lp ℂ 2 μ) :
    complexKoopman μ u hu g v =ᵐ[μ] (v ∘ (u g⁻¹)) :=
  Lp.coeFn_compMeasurePreserving v (hu g⁻¹)

/-- Real L² embeds linearly into complex L² by inclusion of the original
real-valued representatives. -/
def complexify : Lp ℝ 2 μ →ₗ[ℝ] Lp ℂ 2 μ := Complex.ofRealCLM.compLpₗ 2 μ

theorem complexify_norm (v : Lp ℝ 2 μ) : ‖complexify μ v‖ = ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [Complex.ofRealCLM.coeFn_compLp v] with x hx
  change complexify μ v x = _ at hx
  rw [hx]
  exact Complex.norm_real _

theorem complexify_koopman {G : Type*} [Group G] (u : G →* Equiv.Perm X)
    (hu : ∀ g, MeasurePreserving (u g) μ μ) (g : G) (v : Lp ℝ 2 μ) :
    complexify μ (koopman μ u hu g v) = complexKoopman μ u hu g (complexify μ v) := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (koopman μ u hu g v),
    koopman_apply_ae μ u hu g v, complexKoopman_apply_ae μ u hu g (complexify μ v),
    (hu g⁻¹).quasiMeasurePreserving.ae_eq_comp (Complex.ofRealCLM.coeFn_compLp' v)]
    with x h₁ h₂ h₃ h₄
  change complexify μ (koopman μ u hu g v) x = _ at h₁
  exact h₁.trans ((congrArg Complex.ofReal h₂).trans (h₄.symm.trans h₃.symm))

theorem koopman_displacement_norm {G : Type*} [Group G] (u : G →* Equiv.Perm X)
    (hu : ∀ g, MeasurePreserving (u g) μ μ) (g : G) (v : Lp ℝ 2 μ) :
    ‖complexKoopman μ u hu g (complexify μ v) - complexify μ v‖ =
      ‖koopman μ u hu g v - v‖ := by
  rw [← complexify_koopman μ u hu g v, ← map_sub, complexify_norm]

/-- Real form of the elementary convexity estimate for a fixed-subspace
projection. -/
theorem fixed_distance_real {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : G →* H ≃ₗᵢ[ℝ] H)
    (Q : Subgroup G) (v : H) (a : ℝ) (ha : 0 ≤ a)
    (hOrbit : ∀ g ∈ Q, ‖U g v - v‖ ≤ a) :
    ‖v - expectation U Q v‖ ≤ a := by
  let W := fixed U Q
  let w := Wᗮ.starProjection v
  have hEq : v - expectation U Q v = w := (W.starProjection_orthogonal_val v).symm
  rw [hEq]
  by_contra! h
  have hw : w ∈ Wᗮ := Wᗮ.starProjection_apply_mem v
  have hsq : ‖w‖ ^ 2 / 2 < ‖w‖ ^ 2 := by
    linarith only [sq_pos_of_pos (ha.trans_lt h)]
  obtain ⟨g, hg, hmove⟩ := orbit_moves U Q w ‖w‖ (norm_nonneg _) hw hsq
  change ‖w‖ ≤ ‖U g w - w‖ at hmove
  have hFix : U g (W.starProjection v) = W.starProjection v :=
    (W.starProjection_apply_mem v) g hg
  have he : U g w - w = U g v - v := by
    change U g (Wᗮ.starProjection v) - Wᗮ.starProjection v = _
    rw [Submodule.starProjection_orthogonal_val, map_sub, hFix, sub_sub_sub_cancel_right]
  rw [he] at hmove
  exact (not_le_of_gt h) (hmove.trans (hOrbit g hg))

/-- Exact rank-only fixed-column estimate for the original spatial
probability-preserving action. -/
theorem fixed_column_real (n : ℕ) (u : CoordGroup n →* Equiv.Perm X)
    (hu : ∀ g, MeasurePreserving (u g) μ μ) (v : Lp ℝ 2 μ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hGen : ∀ s : POneLetter (n + 1),
      ‖koopman μ u hu (columnGenerator n s).val v - v‖ ≤ δ) :
    ‖v - expectation (koopman μ u hu) (ColumnZero n) v‖ ≤ (pOneFactor n : ℝ) * δ := by
  apply fixed_distance_real _ _ _ _ (by positivity)
  intro g hg
  have hCg := column_displacement n (complexKoopman μ u hu) (complexify μ v) δ hδ
    (fun s => (koopman_displacement_norm μ u hu (columnGenerator n s).val v).trans_le (hGen s))
    ⟨g, hg⟩
  exact (koopman_displacement_norm μ u hu g v).symm.trans_le hCg

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRRealColumnProjection
