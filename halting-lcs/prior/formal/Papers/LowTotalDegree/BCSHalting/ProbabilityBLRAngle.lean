module

public import Papers.LowTotalDegree.BCSHalting.SmallComplementSpanAngle
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! The generic Koopman and angle part of §7, with no finiteness, tracial
quotient, or approximation requirement on the probability-preserving action. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAngle

open MeasureTheory HilbertSubgroupProjection
open CorrectedCodeMatrixAction BinaryAdaptedCoordinates BinarySpanAngle
open ElementaryTupleFixedGeometry SmallComplementSpanAngle

variable {X : Type} [MeasurableSpace X] (μ : Measure X)

/-- Pullback along a measure-preserving transformation is a linear isometry on L². -/
def pullback (f : X → X) (hf : MeasurePreserving f μ μ) :
    Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ where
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
def pullbackEquiv (f : X ≃ X) (hf : MeasurePreserving f μ μ)
    (hInv : MeasurePreserving f.symm μ μ) : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  LinearIsometryEquiv.ofSurjective (pullback μ f hf) (fun v => by
    refine ⟨Lp.compMeasurePreserving f.symm hInv v, ?_⟩
    change Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving f.symm hInv v) = v
    rw [← Lp.compMeasurePreserving_comp_apply v hInv hf]
    have hId : ((f.symm : X → X) ∘ (f : X → X)) = id :=
      funext f.symm_apply_apply
    simp [hId])

/-- The inverse pullbacks form the actual left Koopman action. -/
def koopman {G : Type*} [Group G] (u : G →* Equiv.Perm X)
    (hu : ∀ g, MeasurePreserving (u g) μ μ) : G →* Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun g := pullbackEquiv μ (u g⁻¹) (hu g⁻¹) (by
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

/-- The action on equivalence classes is the inverse pullback from the manuscript. -/
theorem koopman_apply_ae {G : Type*} [Group G] (u : G →* Equiv.Perm X)
    (hu : ∀ g, MeasurePreserving (u g) μ μ) (g : G) (v : Lp ℝ 2 μ) :
    koopman μ u hu g v =ᵐ[μ] (v ∘ (u g⁻¹)) :=
  Lp.coeFn_compMeasurePreserving v (hu g⁻¹)

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "P" => elementary I MatrixMachineWitness.A

/-- At sufficiently large rank, the exact §7 angle holds on every real L²
probability space and every probability-preserving action of the free-ring
elementary group. No local Kazhdan estimate is supplied as a premise. -/
theorem probability_projection_angle (u : P →* Equiv.Perm X)
    (hu : ∀ g, MeasurePreserving (u g) μ μ)
    (V W : Submodule (ZMod 2) (Columns (I := I)))
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2) :
    ‖(expectation (koopman μ u hu) (spanStabilizer V)).comp
      (expectation (koopman μ u hu) (spanStabilizer W)) -
        expectation (koopman μ u hu) (spanStabilizer (V ⊓ W))‖ ≤ 1 / 10000 := by
  apply projection_angle_small_reference (koopman μ u hu) V W hr hV hW
  intro D _ _ hD v hv
  classical
  have hCard : Fintype.card D + Fintype.card (ElementaryTupleFixedGeometry.Complement D) =
      Fintype.card I := by
    let e : D ⊕ ElementaryTupleFixedGeometry.Complement D ≃ I := Equiv.Set.sumCompl D
    simpa only [Fintype.card_sum] using Fintype.card_congr e
  have hBig : 5 ≤ Fintype.card I := (by norm_num : 5 ≤ 10 ^ (12 : ℕ)).trans hr
  have hComp : 3 ≤ Fintype.card (ElementaryTupleFixedGeometry.Complement D) := by omega
  exact EJDiagonalKazhdan.complementary_movement D hComp (koopman μ u hu) v hv


section EventCovariance

open scoped InnerProductSpace symmDiff

variable [IsProbabilityMeasure μ]

/-- Indicator of a measurable event in the actual probability-space L². -/
def event {s : Set X} (hs : MeasurableSet s) : Lp ℝ 2 μ :=
  indicatorConstLp 2 hs (by finiteness) (1 : ℝ)

local notation "𝟙μ" => event μ MeasurableSet.univ

theorem inner_event {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ⟪event μ hs, event μ ht⟫_ℝ = μ.real (s ∩ t) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hs ht

private theorem centered_event_sq {s : Set X} (hs : MeasurableSet s) :
    ‖event μ hs - μ.real s • 𝟙μ‖ ^ 2 = μ.real s * (1 - μ.real s) := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_event, Set.univ_inter,
    Set.inter_univ, Set.inter_self, probReal_univ]
  ring

/-- Real event covariance for any p.m.p. action and any disjoint tested spans.
Ergodicity is stated by its equivalent Hilbert formulation: the globally
fixed L² space consists precisely of the constants. -/
theorem event_covariance (u : P →* Equiv.Perm X)
    (hu : ∀ g, MeasurePreserving (u g) μ μ)
    (V W : Submodule (ZMod 2) (Columns (I := I)))
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2)
    (hVW : V ⊓ W = ⊥)
    (hErg : fixed (koopman μ u hu) ⊤ = ℝ ∙ 𝟙μ)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hS : event μ hs ∈ fixed (koopman μ u hu) (spanStabilizer V))
    (hT : event μ ht ∈ fixed (koopman μ u hu) (spanStabilizer W)) :
    |μ.real (s ∩ t) - μ.real s * μ.real t| ≤ 1 / 10000 *
      Real.sqrt (μ.real s * (1 - μ.real s)) * Real.sqrt (μ.real t * (1 - μ.real t)) := by
  let U := koopman μ u hu
  let D := fixed U ⊤
  let E := fixed U (spanStabilizer V)
  let F := fixed U (spanStabilizer W)
  have ha := probability_projection_angle μ u hu V W hr hV hW
  rw [hVW, BinarySpanStabilizers.spanStabilizer_bot] at ha
  have hproj {q : Set X} (hq : MeasurableSet q) :
      D.starProjection (event μ hq) = μ.real q • 𝟙μ := by
    change (fixed U ⊤).starProjection (event μ hq) = _
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [show fixed U ⊤ = ℝ ∙ 𝟙μ from hErg]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · intro w hw
      rw [show fixed U ⊤ = ℝ ∙ 𝟙μ from hErg] at hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right, inner_event,
        Set.inter_univ, Set.inter_self, probReal_univ, mul_one]
      ring
  have hc := SignCovarianceBounds.centered_covariance_le E F D
    (fixed_anti U le_top) (fixed_anti U le_top) ha hS hT
  rw [hproj hs, hproj ht, real_inner_smul_left, real_inner_smul_right,
    inner_event, inner_event] at hc
  have hnorm {q : Set X} (hq : MeasurableSet q) :
      ‖event μ hq - μ.real q • 𝟙μ‖ = Real.sqrt (μ.real q * (1 - μ.real q)) := by
    rw [← centered_event_sq μ hq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm hs, hnorm ht] at hc
  simpa only [Set.inter_self, probReal_univ, mul_one, Real.norm_eq_abs, mul_assoc] using hc

/-- Both sides of the manuscript's distance separation for two negative
events with common mass and the same mass of their symmetric difference,
as happens for the two independent translates of a nontrivial codeword. -/
theorem two_sided_separation_events (u : P →* Equiv.Perm X)
    (hu : ∀ g, MeasurePreserving (u g) μ μ)
    (V W : Submodule (ZMod 2) (Columns (I := I)))
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2)
    (hVW : V ⊓ W = ⊥)
    (hErg : fixed (koopman μ u hu) ⊤ = ℝ ∙ 𝟙μ)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hS : event μ hs ∈ fixed (koopman μ u hu) (spanStabilizer V))
    (hT : event μ ht ∈ fixed (koopman μ u hu) (spanStabilizer W))
    (hpos : 0 < μ.real s)
    (heq : μ.real t = μ.real s) (hprod : μ.real (s ∆ t) = μ.real s) :
    1 / 2 - 1 / 10000 ≤ μ.real s ∧ μ.real s ≤ 1 / 2 + 1 / 10000 := by
  have hj : μ.real (s ∩ t) = μ.real s / 2 := by
    have h := measureReal_symmDiff_eq (μ := μ) hs ht
    have hst := measureReal_sdiff_add_inter (μ := μ) (s := s) ht
    have hts := measureReal_sdiff_add_inter (μ := μ) (s := t) hs
    rw [Set.inter_comm t s] at hts
    linarith only [h, hst, hts, hprod, heq]
  have hcov := event_covariance μ u hu V W hr hV hW hVW hErg hs ht hS hT
  have hv : 0 ≤ μ.real s * (1 - μ.real s) := by
    rw [← centered_event_sq μ hs]
    positivity
  rw [hj, heq, mul_assoc, Real.mul_self_sqrt hv, ← pow_two] at hcov
  obtain ⟨hl, hu'⟩ := abs_le.mp (SignCovarianceBounds.separation_of_covariance hpos
    (by norm_num : (0 : ℝ) ≤ 1 / 10000) hcov)
  exact ⟨by linarith only [hl], by linarith only [hu']⟩

end EventCovariance

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAngle
