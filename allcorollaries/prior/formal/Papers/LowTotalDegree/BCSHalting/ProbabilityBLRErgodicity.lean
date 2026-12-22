module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRCodeSeparation
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Tactic

/-! The probability-space ergodicity hypothesis in the §7 covariance
proof is exactly the usual measurable-event hypothesis. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRErgodicity

open Filter Function Set MeasureTheory HilbertSubgroupProjection ProbabilityBLRAngle

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] (u : G →* Equiv.Perm X)
variable (hu : ∀ g : G, MeasurePreserving (u g) μ μ)

/-- Every invariant measurable event is null or conull. -/
def EventErgodic : Prop :=
  ∀ s : Set X, MeasurableSet s → (∀ g : G, (u g) ⁻¹' s =ᵐ[μ] s) →
    EventuallyEmptyOrUniv s (ae μ)

private theorem event_ones : event μ MeasurableSet.univ =ᵐ[μ] const X (1 : ℝ) := by
  refine (indicatorConstLp_coeFn (p := 2) (μ := μ)
    (hs := MeasurableSet.univ) (hμs := by finiteness) (c := (1 : ℝ))).mono ?_
  intro x hx
  simpa only [event, Set.indicator_univ, Function.const_apply] using hx

/-- The usual measurable-event definition of ergodicity gives exactly the
constant fixed L² vectors required in the projection-angle argument. -/
theorem fixed_eq_constants (h : EventErgodic μ u) :
    fixed (koopman μ u hu) ⊤ = ℝ ∙ event μ MeasurableSet.univ := by
  apply le_antisymm
  · intro v hv
    have hInv (g : G) : v ∘ u g =ᵐ[μ] v := by
      have hp := koopman_apply_ae μ u hu g⁻¹ v
      rw [hv _ (Subgroup.mem_top _), inv_inv] at hp
      exact hp.symm
    let w := (Lp.aestronglyMeasurable v).mk v
    have hw : v =ᵐ[μ] w := (Lp.aestronglyMeasurable v).ae_eq_mk
    have hmw : Measurable w := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
    have hwInv (g : G) : w ∘ u g =ᵐ[μ] w := by
      exact (((hu g).quasiMeasurePreserving.ae_eq_comp hw).symm.trans (hInv g)).trans hw
    obtain ⟨c, hc⟩ : ∃ c, w =ᵐ[μ] const X c := by
      refine exists_eventuallyEq_const_of_forall_separating MeasurableSet ?_
      intro U hU
      change (∀ᵐ x ∂μ, x ∈ w ⁻¹' U) ∨ (∀ᵐ x ∂μ, x ∉ w ⁻¹' U)
      refine eventuallyEmptyOrUniv_iff.mp (h (w ⁻¹' U) (hmw hU) fun g => ?_)
      refine ((hwInv g).mono fun x hx => ?_).set_eq
      rw [← Set.preimage_comp, Set.mem_preimage, Set.mem_preimage, hx]
    refine Submodule.mem_span_singleton.mpr ⟨c, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_smul c (event μ MeasurableSet.univ), event_ones μ, hw, hc]
      with x h1 h2 h3 h4
    simpa only [Pi.smul_apply, Function.const_apply, smul_eq_mul, h2, mul_one, h3, h4] using h1
  · apply Submodule.span_le.mpr
    intro v hv
    obtain rfl := Set.mem_singleton_iff.mp hv
    intro g _
    apply Lp.ext
    have hOne := event_ones μ
    filter_upwards [koopman_apply_ae μ u hu g _,
      (hu g⁻¹).quasiMeasurePreserving.ae_eq_comp hOne, hOne] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)

section BinaryCode

open CorrectedCodeMatrixAction BinaryAdaptedCoordinates BinarySpanAngle BinaryBLRRows
open ProbabilityBLRCodeSeparation
open scoped symmDiff

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "P" => elementary I MatrixMachineWitness.A
local notation "stab" => spanStabilizer (A := MatrixMachineWitness.A)

/-- Both manuscript separation bounds on the original reference-sign
code for any spatial p.m.p. action satisfying usual event ergodicity. -/
theorem event_ergodic_codewords_separated (v : P →* Equiv.Perm X)
    (hv : ∀ r : P, MeasurePreserving (v r) μ μ) (hErg : EventErgodic μ v)
    {a b : Columns (I := I)} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hsum : a + b ≠ 0)
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hInvA : ∀ r ∈ stab (line a), actEvent v r A =ᵐ[μ] A)
    (hInvB : ∀ r ∈ stab (line a), actEvent v r B =ᵐ[μ] B)
    (hAddA : ∀ x y, orbit v ha A (x + y) =ᵐ[μ] orbit v ha A x ∆ orbit v ha A y)
    (hAddB : ∀ x y, orbit v ha B (x + y) =ᵐ[μ] orbit v ha B x ∆ orbit v ha B y)
    (hne : ¬ A =ᵐ[μ] B) :
    1 / 2 - 1 / 10000 ≤ μ.real (A ∆ B) ∧ μ.real (A ∆ B) ≤ 1 / 2 + 1 / 10000 :=
  reference_codewords_separated μ v hv ha hb hab hsum hr (fixed_eq_constants μ v hv hErg)
    A B hA hB hInvA hInvB hAddA hAddB hne

end BinaryCode

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRErgodicity
