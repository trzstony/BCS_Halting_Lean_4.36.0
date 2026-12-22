module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRReferenceOrbit
public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRConditionalMargins
import Mathlib.Tactic

/-! In a spatial p.m.p. action the conditional signed means transport
equivariantly. In particular the line mean is independent of the auxiliary
vector used in its predictor. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMeanCovariance

open MeasureTheory Filter Set ProbabilityBLRInvariantSigma ProbabilityBLRAngle
open ProbabilityBLRCodeSeparation ProbabilityBLRConditionalEvents ProbabilityBLRMaskedSigns
open ProbabilityBLRReferenceOrbit
open HilbertSubgroupProjection
open scoped MeasureTheory symmDiff

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] (u : G →* Equiv.Perm X)
variable (hu : ∀ g : G, MeasurePreserving (u g) μ μ)

local notation "U" => koopman μ u hu

/-- Transport a sign L² vector along the actual spatial action. -/
theorem sign_transport (g : G) {D : Set X} (hD : MeasurableSet D) :
    U g (masked μ MeasurableSet.univ hD) =
      masked μ MeasurableSet.univ (hD.preimage (hu g⁻¹).measurable) := by
  apply Lp.ext
  have hd := masked_ae μ MeasurableSet.univ hD
  have ht := masked_ae μ MeasurableSet.univ (hD.preimage (hu g⁻¹).measurable)
  rw [Set.indicator_univ] at hd ht
  filter_upwards [koopman_apply_ae μ u hu g (masked μ MeasurableSet.univ hD),
    (hu g⁻¹).quasiMeasurePreserving.ae_eq_comp hd, ht] with x hx hy hz
  rw [hx, hy, hz]
  rfl

omit [IsProbabilityMeasure μ] in
/-- A signed negative-event equality modulo null sets preserves its
actual conditional mean. -/
theorem mean_congr (H : Subgroup G) {D E : Set X} (h : D =ᵐ[μ] E) :
    mean μ u H (signValue D) =ᵐ[μ] mean μ u H (signValue E) := by
  apply condExp_congr_ae
  filter_upwards [h] with x hx
  by_cases hd : x ∈ D
  · rw [signValue_mem D hd, signValue_mem E (hx.mp hd)]
  · rw [signValue_notMem D hd, signValue_notMem E (fun he => hd (hx.mpr he))]

/-- Exact covariance of the conditional signed mean under conjugacy. -/
theorem mean_transport (hu : ∀ g : G, MeasurePreserving (u g) μ μ) (g : G)
    (H : Subgroup G) {D : Set X} (hD : MeasurableSet D) :
    mean μ u (H.map (MulAut.conj g).toMonoidHom) (signValue ((u g⁻¹) ⁻¹' D)) =ᵐ[μ]
      mean μ u H (signValue D) ∘ u g⁻¹ := by
  let U' := koopman μ u hu
  let H' := H.map (MulAut.conj g).toMonoidHom
  let x := masked μ MeasurableSet.univ hD
  let x' := masked μ MeasurableSet.univ (hD.preimage (hu g⁻¹).measurable)
  have he : U' g (expectation U' H x) = expectation U' H' x' := by
    rw [expectation_covariance U' H g, sign_transport μ u hu g hD]
  have h1 := masked_projection_ae μ u hu H
    (MeasurableSet.univ (m := invariantSigma μ u H)) hD
  have h2 := masked_projection_ae μ u hu H'
    (MeasurableSet.univ (m := invariantSigma μ u H'))
    (hD.preimage (hu g⁻¹).measurable)
  rw [Set.indicator_univ] at h1 h2
  change expectation U' H x =ᵐ[μ] mean μ u H (signValue D) at h1
  change expectation U' H' x' =ᵐ[μ] _ at h2
  have h3 := koopman_apply_ae μ u hu g (expectation U' H x)
  rw [he] at h3
  exact h2.symm.trans (h3.trans ((hu g⁻¹).quasiMeasurePreserving.ae_eq_comp h1))

private theorem subgroup_conj_of_mem (H : Subgroup G) {g : G} (hg : g ∈ H) :
    H.map (MulAut.conj g).toMonoidHom = H := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact H.mul_mem (H.mul_mem hg hy) (H.inv_mem hg)
  · intro hx
    refine ⟨g⁻¹ * x * g, H.mul_mem (H.mul_mem (H.inv_mem hg) hx) hg, ?_⟩
    change g * (g⁻¹ * x * g) * g⁻¹ = x
    group

/-- Translating the predicted sign by an element of the conditioning
subgroup leaves the conditional mean unchanged. -/
theorem mean_translate_member (hu : ∀ g : G, MeasurePreserving (u g) μ μ) (H : Subgroup G)
    {g : G} (hg : g ∈ H) {D : Set X} (hD : MeasurableSet D) :
    mean μ u H (signValue ((u g⁻¹) ⁻¹' D)) =ᵐ[μ] mean μ u H (signValue D) := by
  have h := mean_transport μ u hu g H hD
  rw [subgroup_conj_of_mem H hg] at h
  exact h.trans (measurable_ae_comp μ u H (mean_measurable μ u H _) g⁻¹ (H.inv_mem hg))

section BinaryOrbit

open CorrectedCodeMatrixAction BinaryAdaptedCoordinates BinaryLinearElementary BinarySpanAngle
open BinaryFrameTransitivity BinaryBLRRows BinaryPointwiseSpanFixer BinarySpanTransport

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "V" => Columns (I := I)
local notation "P" => elementary I MatrixMachineWitness.A
local notation "stab" => spanStabilizer (A := MatrixMachineWitness.A)
local notation "k" => binaryGL (I := I) (A := MatrixMachineWitness.A)

variable (v : (CorrectedCodeMatrixAction.elementary I MatrixMachineWitness.A) →* Equiv.Perm X)

omit [IsProbabilityMeasure μ] in
/-- The predictor covaries under the binary matrix action before correction. -/
theorem pred_transport (f : OrbitFamily μ v) (M : (Matrix I I (ZMod 2))ˣ) (a w : V) :
    actEvent v (k M) (pred μ v f a w) =ᵐ[μ]
      pred μ v f (linearOfUnit M a) (linearOfUnit M w) := by
  unfold actEvent pred
  rw [Set.preimage_symmDiff, ← map_add]
  exact (f.transport M w).symmDiff (f.transport M (w+a))

omit [IsProbabilityMeasure μ] in
/-- The failure event also covaries, giving the uniform original independent
pair defect in the manuscript. -/
theorem fail_transport (f : OrbitFamily μ v) (M : (Matrix I I (ZMod 2))ˣ) (a w : V) :
    actEvent v (k M) (fail μ v f a w) =ᵐ[μ]
      fail μ v f (linearOfUnit M a) (linearOfUnit M w) := by
  unfold actEvent fail
  rw [Set.preimage_symmDiff, Set.preimage_symmDiff, ← map_add]
  exact ((f.transport M a).symmDiff (f.transport M w)).symmDiff (f.transport M (a+w))

omit [IsProbabilityMeasure μ] in
theorem defect_uniform (hv : ∀ g : P, MeasurePreserving (v g) μ μ)
    (f : OrbitFamily μ v) {a b c d : V}
    (hab : LinearIndependent (ZMod 2) ![a, b]) (hcd : LinearIndependent (ZMod 2) ![c, d]) :
    μ.real (fail μ v f a b) = μ.real (fail μ v f c d) := by
  obtain ⟨M, hM⟩ := frame_transitive ![a, b] ![c, d] hab hcd
  have ha : linearOfUnit M a = c := hM 0
  have hb : linearOfUnit M b = d := hM 1
  have he := fail_transport μ v f M a b
  rw [ha,hb] at he
  have he' := measure_congr he
  change μ ((v (k M)⁻¹) ⁻¹' fail μ v f a b) = _ at he'
  rw [(hv (k M)⁻¹).measure_preimage (fail_measurable μ v f a b).nullMeasurableSet] at he'
  exact congrArg ENNReal.toReal he'

/-- The line mean does not depend on which auxiliary vector was used. -/
theorem common_line_mean (hv : ∀ g : P, MeasurePreserving (v g) μ μ)
    (f : OrbitFamily μ v) {a w w' : V}
    (haw : LinearIndependent (ZMod 2) ![a, w]) (haw' : LinearIndependent (ZMod 2) ![a, w']) :
    mean μ v (stab (line a)) (signValue (pred μ v f a w)) =ᵐ[μ]
      mean μ v (stab (line a)) (signValue (pred μ v f a w')) := by
  obtain ⟨M, ha, hw⟩ := fixes_first_frame_transitive haw haw'
  have hM : k M ∈ stab (line a) := by
    apply pointwise_mem_spanStabilizer (line a)
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, ha]
  have ht := pred_transport μ v f M a w
  rw [ha,hw] at ht
  exact (mean_translate_member μ v hv (stab (line a)) hM
    (pred_measurable μ v f a w)).symm.trans (mean_congr μ v (stab (line a)) ht)

end BinaryOrbit
end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMeanCovariance
