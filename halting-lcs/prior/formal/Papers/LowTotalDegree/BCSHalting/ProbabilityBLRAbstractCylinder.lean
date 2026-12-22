module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRInvariantIteration
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Tactic

/-! Finite cylinder approximation and unique Hamming-isometric extension
for the manuscript's spatial sign-sequence model. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractCylinder

open MeasureTheory Filter Set
open ProbabilityBLRSignCompleteness ProbabilityBLRInvariantIteration
open scoped ENNReal symmDiff

variable {G : Type} (μ : Measure (G → Bool)) [IsProbabilityMeasure μ]

/-- The measurable events depending on finitely many signs. -/
def finiteEvents : Set (Events μ) :=
  {A | A.neg ∈ measurableCylinders (fun _ : G => Bool)}

theorem finiteEvents_dense : Dense (finiteEvents μ) := by
  let C := measurableCylinders (fun _ : G => Bool)
  have hRing : IsSetRing C :=
    ⟨empty_mem_measurableCylinders _, fun _ _ hs ht => union_mem_measurableCylinders hs ht,
      fun _ _ hs ht => sdiff_mem_measurableCylinders hs ht⟩
  have hCover : ∃ D : Set (Set (G → Bool)), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, by simp, ?_, by simp⟩
    exact Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _)
  rw [Metric.dense_iff]
  intro A ε hε
  obtain ⟨s, hs, hdist⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    hRing hCover generateFrom_measurableCylinders.symm A.measurable_neg
    (ENNReal.ofReal_pos.mpr hε)
  refine ⟨⟨s, MeasurableSet.of_mem_measurableCylinders hs⟩, ?_, hs⟩
  change μ.real (s ∆ A.neg) < ε
  rw [← ENNReal.toReal_ofReal hε.le]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hdist

variable {B : Type*} [MetricSpace B] [CompleteSpace B]
variable (cyl : finiteEvents μ → B)

/-- The unique extension of an isometry from finite cylinder events. -/
def extend : Events μ → B := (finiteEvents_dense μ).extend cyl

omit [CompleteSpace B] in
theorem extend_cylinder (hi : Isometry cyl) (A : finiteEvents μ) :
    extend μ cyl A = cyl A :=
  (finiteEvents_dense μ).extend_of_ind hi.uniformContinuous A

theorem extend_isometry (hi : Isometry cyl) : Isometry (extend μ cyl) := by
  apply Isometry.of_dist_eq
  have hc : Continuous (extend μ cyl) :=
    ((finiteEvents_dense μ).uniformContinuous_extend hi.uniformContinuous).continuous
  refine isClosed_property2 (finiteEvents_dense μ).denseRange_val
    (isClosed_eq ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
      (continuous_fst.dist continuous_snd)) (fun A D => ?_)
  rw [extend_cylinder μ cyl hi A, extend_cylinder μ cyl hi D]
  exact hi.dist_eq A D

theorem extend_equivariant (hi : Isometry cyl)
    {f : Events μ → Events μ} (hf : Continuous f)
    {F : B → B} (hF : Continuous F)
    (hfC : ∀ A : finiteEvents μ, f A ∈ finiteEvents μ)
    (h : ∀ A : finiteEvents μ, cyl ⟨f A, hfC A⟩ = F (cyl A)) (A : Events μ) :
    extend μ cyl (f A) = F (extend μ cyl A) := by
  have hc := (extend_isometry μ cyl hi).continuous
  refine isClosed_property (finiteEvents_dense μ).denseRange_val
    (isClosed_eq (hc.comp hf) (hF.comp hc)) (fun C => ?_) A
  change extend μ cyl (⟨f C, hfC C⟩ : finiteEvents μ) =
    F (extend μ cyl (C : Events μ))
  rw [extend_cylinder μ cyl hi, extend_cylinder μ cyl hi]
  exact h C

/-- A binary operation respected on cylinders is respected on all measurable
events, provided both operations are continuous in their Hamming metrics. -/
theorem extend_binary (hi : Isometry cyl)
    {f : Events μ → Events μ → Events μ} (hf : Continuous fun p : Events μ × Events μ => f p.1 p.2)
    {F : B → B → B} (hF : Continuous fun p : B × B => F p.1 p.2)
    (hfC : ∀ A D : finiteEvents μ, f A D ∈ finiteEvents μ)
    (h : ∀ A D : finiteEvents μ, cyl ⟨f A D, hfC A D⟩ = F (cyl A) (cyl D))
    (A D : Events μ) : extend μ cyl (f A D) = F (extend μ cyl A) (extend μ cyl D) := by
  have hc := (extend_isometry μ cyl hi).continuous
  refine isClosed_property2 (finiteEvents_dense μ).denseRange_val
    (p := fun S T => extend μ cyl (f S T) = F (extend μ cyl S) (extend μ cyl T))
    (isClosed_eq (hc.comp hf)
    (hF.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)))) (fun C E => ?_) A D
  change extend μ cyl (⟨f C E, hfC C E⟩ : finiteEvents μ) =
    F (extend μ cyl (C : Events μ)) (extend μ cyl (E : Events μ))
  rw [extend_cylinder μ cyl hi, extend_cylinder μ cyl hi, extend_cylinder μ cyl hi]
  exact h C E

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractCylinder
