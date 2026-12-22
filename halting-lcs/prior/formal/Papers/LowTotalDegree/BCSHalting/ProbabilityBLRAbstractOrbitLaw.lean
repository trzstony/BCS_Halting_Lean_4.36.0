module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractCylinder
public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractCylinderBoolean
import Mathlib.Tactic

/-! The genuine Kolmogorov law of the translates of a Boolean event, given
only a normalized finitely additive Boolean probability mass. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractOrbitLaw

open Order Set MeasureTheory
open ProbabilityBLRAbstractCylinderBoolean
open scoped ENNReal BigOperators symmDiff

variable {B G : Type} [BooleanAlgebra B]

/-- Finite additivity is sufficient for constructing the spatial orbit law.
The complete metric structure is used separately for the inverse map. -/
structure Mass (B : Type*) [BooleanAlgebra B] where
  value : B → ℝ≥0∞
  bot : value ⊥ = 0
  top : value ⊤ = 1
  add : ∀ {a b}, Disjoint a b → value (a ⊔ b) = value a + value b

variable (m : Mass B) (b : G → B)

private theorem evaluate_empty (I : Finset G) : evaluate b I ∅ = ⊥ := by
  apply repr_injective
  rw [repr_evaluate, cylinder_empty, Set.preimage_empty, repr_bot]

private theorem evaluate_univ (I : Finset G) : evaluate b I Set.univ = ⊤ := by
  apply repr_injective
  rw [repr_evaluate, cylinder_univ, Set.preimage_univ, repr_top]

private theorem evaluate_union (I : Finset G) (S T : Set (I → Bool)) :
    evaluate b I (S ∪ T) = evaluate b I S ⊔ evaluate b I T := by
  apply repr_injective
  rw [repr_evaluate, repr_sup, repr_evaluate, repr_evaluate, ← Set.preimage_union,
    union_cylinder_same]

private theorem evaluate_disjoint (I : Finset G) {S T : Set (I → Bool)} (h : Disjoint S T) :
    Disjoint (evaluate b I S) (evaluate b I T) := by
  rw [disjoint_iff]
  apply repr_injective
  rw [repr_inf, repr_evaluate, repr_evaluate, repr_bot, ← Set.preimage_inter,
    inter_cylinder_same, Set.disjoint_iff_inter_eq_empty.mp h, cylinder_empty,
    Set.preimage_empty]

private theorem mass_sum (I : Finset G) (Q : Finset (I → Bool)) :
    (∑ q ∈ Q, m.value (evaluate b I {q})) = m.value (evaluate b I (Q : Set (I → Bool))) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [evaluate_empty, m.bot]
  | insert q Q hq ih =>
    have hDis : Disjoint ({q} : Set (I → Bool)) (Q : Set (I → Bool)) :=
      Set.disjoint_singleton_left.mpr hq
    rw [Finset.sum_insert hq, ih, Finset.coe_insert, ← Set.singleton_union, evaluate_union,
      m.add (evaluate_disjoint b I hDis)]

/-- Each finite-dimensional marginal is a weighted sum of Dirac masses. -/
def marginal (I : Finset G) : Measure (I → Bool) := by
  classical
  exact Measure.sum (fun q : I → Bool => m.value (evaluate b I {q}) • Measure.dirac q)

theorem marginal_apply (I : Finset G) (S : Set (I → Bool)) (hS : MeasurableSet S) :
    marginal m b I S = m.value (evaluate b I S) := by
  classical
  let Q := Finset.univ.filter (· ∈ S)
  have hQ : (Q : Set (I → Bool)) = S := by ext q; simp [Q]
  rw [marginal, Measure.sum_apply _ hS, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS,
    Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  exact (mass_sum m b I Q).trans (congrArg (fun U => m.value (evaluate b I U)) hQ)

instance marginal_isProbability (I : Finset G) : IsProbabilityMeasure (marginal m b I) := by
  constructor
  rw [marginal_apply _ _ _ _ MeasurableSet.univ, evaluate_univ, m.top]

theorem marginals_consistent :
    IsProjectiveMeasureFamily (α := fun _ : G => Bool) (marginal m b) := by
  intro I J hJI
  ext S hS
  have hM : Measurable (Finset.restrict₂ (π := fun _ : G => Bool) hJI : (I → Bool) → J → Bool) :=
    Finset.measurable_restrict₂ (X := fun _ : G => Bool) _
  rw [Measure.map_apply hM hS, marginal_apply _ _ _ _ hS,
    marginal_apply _ _ _ _ (hM hS)]
  congr 1
  apply evaluate_congr
  ext x
  rfl

/-- The actual sign-sequence law, with no extra representation hypothesis. -/
def law : Measure (G → Bool) := projectiveLimit (marginal m b) (marginals_consistent m b)

instance law_isProbability : IsProbabilityMeasure (law m b) :=
  isProbabilityMeasure_projectiveLimit (marginals_consistent m b)

theorem law_cylinder (I : Finset G) (S : Set (I → Bool)) (hS : MeasurableSet S) :
    law m b (cylinder I S) = m.value (evaluate b I S) := by
  exact ((isProjectiveLimit_projectiveLimit (marginals_consistent m b)).measure_cylinder I hS).trans
    (marginal_apply m b I S hS)

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractOrbitLaw
