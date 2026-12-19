module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMeanCovariance
public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRParityRows
import Mathlib.Tactic

/-! Apply the generic weak and margin estimates to the actual §7 binary
spans and their independent-pair failure events. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRRowBounds

open MeasureTheory Filter Set HilbertSubgroupProjection
open ProbabilityBLRInvariantSigma ProbabilityBLRAngle ProbabilityBLRReferenceOrbit
open ProbabilityBLRCodeSeparation
open ProbabilityBLRMeanCovariance ProbabilityBLRMaskedSigns
open ProbabilityBLRWeakMass ProbabilityBLRMarginMass
open ProbabilityBLRConditionalMargins ProbabilityBLRParityRows
open CorrectedCodeMatrixAction BinaryAdaptedCoordinates BinarySpanAngle BinaryBLRRows
open BinarySpanStabilizers
open scoped symmDiff

variable {I X : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
local notation "V" => Columns (I := I)
local notation "P" => elementary I MatrixMachineWitness.A
local notation "stab" => spanStabilizer (A := MatrixMachineWitness.A)
local notation "Span" => Submodule (ZMod 2) V

variable (u : (CorrectedCodeMatrixAction.elementary I MatrixMachineWitness.A) →* Equiv.Perm X)


private theorem event_fixed_of_invMeasurable
    (hu : ∀ g : P, MeasurePreserving (u g) μ μ) (K : Subgroup P) {S : Set X}
    (hS : MeasurableSet[invariantSigma μ u K] S) :
    event μ (invariantSigma_le μ u K _ hS) ∈ fixed (koopman μ u hu) K := by
  rw [fixed_eq_lpMeas μ u hu K]
  exact mem_lpMeas_indicatorConstLp (invariantSigma_le μ u K) hS (by finiteness)

/-- Weak probability of the actual row, with no auxiliary row distribution
or conditional-mean premise. -/
theorem weak_row (hu : ∀ g : P, MeasurePreserving (u g) μ μ) (f : OrbitFamily μ u) {b c a v w : V}
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hErg : fixed (koopman μ u hu) ⊤ = ℝ ∙ event μ MeasurableSet.univ)
    (hbc : LinearIndependent (ZMod 2) ![b, c]) (ha : a ≠ 0)
    (hv : v ∉ line a) (hw : w ∉ plane a v)
    (hSmall : μ.real (fail μ u f b c) ≤ 1 / 100) :
    μ.real (weak μ u (stab (line a)) (pred μ u f a v)) ≤
      800 * (1 / 10000 : ℝ) ^ 2 * μ.real (fail μ u f b c) := by
  let B := weak μ u (stab (line a)) (pred μ u f a v)
  let ε := μ.real (fail μ u f b c)
  have hB := weak_measurable μ u (stab (line a)) (pred μ u f a v)
  have hLine₂ : Module.finrank (ZMod 2) (line a) ≤ 2 :=
    (finrank_line_le _).trans (by norm_num)
  have hMain := probability_projection_angle μ u hu (plane a v) (plane a w) hr
    (finrank_plane_le _ _) (finrank_plane_le _ _)
  rw [inf_planes_eq_line hw] at hMain
  have hJoint (S : Span) (hS : Module.finrank (ZMod 2) S ≤ 2)
      (hDis : line a ⊓ S = ⊥) {D : Set X}
      (hD : MeasurableSet[invariantSigma μ u (stab S)] D) (hEq : μ.real D = ε) :
      μ.real (B ∩ D) ≤ μ.real B * ε + (1 / 10000 : ℝ) * Real.sqrt (μ.real B * ε) := by
    have hC := event_covariance μ u hu (line a) S hr hLine₂ hS hDis hErg
      (invariantSigma_le μ u _ _ hB) (invariantSigma_le μ u _ _ hD)
      (event_fixed_of_invMeasurable μ u hu _ hB) (event_fixed_of_invMeasurable μ u hu _ hD)
    rw [hEq] at hC
    exact TracialMajorityWeakMass.intersection_le_of_covariance
      (measureReal_nonneg (μ := μ) (s := B)) (by norm_num) hC
  have hw' : w ∉ line a := fun h => hw (line_le_plane_left _ _ h)
  obtain ⟨hP₁, hP₂⟩ := weak_independent_pairs hv hw
  have hc₁ := hJoint (plane v w) (finrank_plane_le _ _)
    (line_inf_plane_eq_bot ha hv hw) (fail_invMeasurable μ u f v w)
    (defect_uniform μ u hu f hP₁ hbc)
  have hc₂ := hJoint (plane (v + a) (w + a)) (finrank_plane_le _ _)
    (shifted_line_inf_plane_eq_bot ha hv hw) (fail_invMeasurable μ u f (v + a) (w + a))
    (defect_uniform μ u hu f hP₂ hbc)
  exact weak_mass_from_intersections μ u hu (stab (plane a v)) (stab (plane a w))
    (stab (line a)) (spanStabilizer_anti (line_le_plane_left _ _))
    (spanStabilizer_anti (line_le_plane_left _ _)) hMain
    (pred_invMeasurable μ u f a v) (pred_invMeasurable μ u f a w)
    (common_line_mean μ u hu f (independent_of_notMem_line ha hv)
      (independent_of_notMem_line ha hw'))
    (Eventually.of_forall (weak_cover μ u f a v w)) (measureReal_nonneg (μ := μ)) hSmall hc₁ hc₂

/-- The good-event exception bound for the actual row tested over a plane.
It is 800 theta²ρ for the weak mean plus 400 theta²ρ for the margin. -/
theorem good_row (hu : ∀ g : P, MeasurePreserving (u g) μ μ) 
    (f : OrbitFamily μ u) {b c a v : V} {W : Span}
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hErg : fixed (koopman μ u hu) ⊤ = ℝ ∙ event μ MeasurableSet.univ)
    (hbc : LinearIndependent (ZMod 2) ![b, c]) (ha : a ≠ 0)
    (haW : a ∈ W) (hvW : v ∉ W) (hW : Module.finrank (ZMod 2) W ≤ 2)
    (hSmall : μ.real (fail μ u f b c) ≤ 1 / 100) :
    μ.real (good μ u (stab (line a)) (stab W) (pred μ u f a v))ᶜ ≤
      1200 * (1 / 10000 : ℝ) ^ 2 * μ.real (fail μ u f b c) := by
  have hLineW := line_le_of_mem haW
  have hv : v ∉ line a := fun h => hvW (hLineW h)
  have hInf : W ⊓ plane a v = line a := by
    apply le_antisymm
    · intro x hx
      have hxW : x ∈ W := hx.1
      apply mem_line.mpr
      rcases mem_plane.mp hx.2 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hvW hxW).elim
      · have hs := W.add_mem haW hxW
        rw [← add_assoc, BinaryBLRRows.add_self, zero_add] at hs
        exact (hvW hs).elim
    · exact le_inf hLineW (line_le_plane_left _ _)
  have hI : 3 ≤ Fintype.card I := (by norm_num : 3 ≤ 10 ^ (12 : ℕ)).trans hr
  obtain ⟨w, hw⟩ := exists_outside_plane hI a v
  have hWeak := weak_row μ u hu f hr hErg hbc ha hv hw hSmall
  have hAngle := probability_projection_angle μ u hu W (plane a v) hr hW (finrank_plane_le _ _)
  rw [hInf] at hAngle
  have hFixed (S : Span) (hS : line a ≤ S) :
      MeasurableSet[invariantSigma μ u (stab S)] (f.neg a) := by
    refine ⟨f.measurable_neg a, fun g hg => ?_⟩
    have he := f.fixed_neg a g⁻¹ (spanStabilizer_anti hS ((stab _).inv_mem hg))
    simpa only [actEvent, inv_inv] using he
  have hM := margin_mass_from_angle μ u hu (stab W) (stab (plane a v)) (stab (line a)) hAngle
    (pred_invMeasurable μ u f a v) (hFixed W hLineW)
    (hFixed (plane a v) (line_le_plane_left _ _)) (hFixed _ le_rfl)
  rw [pred_disagreement μ u f a v, defect_uniform μ u hu f (alternate_pred_pair ha hv) hbc] at hM
  have hg := good_compl_bound μ u (stab (line a)) (stab W) (pred μ u f a v)
  have hh := hg.trans (add_le_add hWeak hM)
  exact hh.trans_eq (by ring)

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRRowBounds
