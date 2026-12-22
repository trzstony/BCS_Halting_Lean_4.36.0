module
public import Papers.LowTotalDegree.BCSHalting.WeightedCutReplacement
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! Finite maximal disjoint exceptional families. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedCutExceptions
open Finset WeightedCutGreedy
open scoped BigOperators
variable {X : Type} [Finite X] [DecidableEq X]

theorem maximal_bad (Bad : Finset X → Prop) (hBad : ∀ S, Bad S → S.Nonempty) :
    ∃ D : Finset (Finset X), (∀ S ∈ D, Bad S) ∧
      (D : Set (Finset X)).Pairwise Disjoint ∧
      ∀ S, Disjoint S (D.biUnion id) → ¬ Bad S := by
  classical
  let := Fintype.ofFinite X
  let C : Finset (Finset (Finset X)) := (Finset.univ : Finset (Finset (Finset X))).filter
    (fun D : Finset (Finset X) => (∀ S ∈ D, Bad S) ∧ (D : Set (Finset X)).Pairwise Disjoint)
  have hC (D : Finset (Finset X)) :
      D ∈ C ↔ (∀ S ∈ D, Bad S) ∧ (D : Set (Finset X)).Pairwise Disjoint := by
    simp [C]
  have hne : C.Nonempty := ⟨∅, (hC _).mpr (by simp [Set.Pairwise])⟩
  obtain ⟨D, hD, hmax⟩ := exists_max_image C Finset.card hne
  obtain ⟨hbd, hd⟩ := (hC D).mp hD
  refine ⟨D, hbd, hd, ?_⟩
  intro S hdis hbad
  obtain ⟨x, hx⟩ := hBad S hbad
  have hND : S ∉ D := by
    intro hi
    exact Finset.disjoint_left.mp hdis hx (mem_biUnion.mpr ⟨S, hi, hx⟩)
  have hnew : insert S D ∈ C := by
    apply (hC _).mpr
    constructor
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact hbad
      · exact hbd A hA
    · rw [coe_insert, Set.pairwise_insert]
      refine ⟨hd, ?_⟩
      intro A hA _
      have hh := (Finset.disjoint_biUnion_right S D id).mp hdis A hA
      exact ⟨hh, hh.symm⟩
  have hh := hmax _ hnew
  rw [Finset.card_insert_of_notMem hND] at hh
  omega

omit [Finite X] in
theorem mass_disjoint_union (μ : X → ℝ) (D : Finset (Finset X))
    (hd : (D : Set (Finset X)).Pairwise Disjoint) :
    mass μ (D.biUnion id) = ∑ S ∈ D, mass μ S := by
  unfold mass
  exact Finset.sum_biUnion hd

omit [Finite X] in
theorem mass_union_le (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (A B : Finset X) :
    mass μ (A ∪ B) ≤ mass μ A + mass μ B := by
  have h := mass_split μ A B
  unfold mass
  have he : A ∪ B = (A \ B) ∪ B := by ext x; simp
  rw [he, Finset.sum_union (Finset.sdiff_disjoint : Disjoint (A \ B) B)]
  change mass μ (A \ B) + mass μ B ≤ mass μ A + mass μ B
  have hpos : 0 ≤ mass μ (A ∩ B) := Finset.sum_nonneg fun x _ => hμ x
  linarith

omit [DecidableEq X] in
/-- Two independent exceptional families may be discarded together
with an additive mass budget, and neither kind of bad set remains. -/
theorem discard_two (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (BadA BadB : Finset X → Prop)
    (ha : ∀ S, BadA S → S.Nonempty) (hb : ∀ S, BadB S → S.Nonempty)
    (A B : ℝ)
    (hA : ∀ D : Finset (Finset X), (D : Set (Finset X)).Pairwise Disjoint →
      (∀ S ∈ D, BadA S) → (∑ S ∈ D, mass μ S) ≤ A)
    (hB : ∀ D : Finset (Finset X), (D : Set (Finset X)).Pairwise Disjoint →
      (∀ S ∈ D, BadB S) → (∑ S ∈ D, mass μ S) ≤ B) :
    ∃ R : Finset X, mass μ R ≤ A + B ∧ ∀ S, Disjoint S R → ¬ BadA S ∧ ¬ BadB S := by
  classical
  obtain ⟨DA, hDA, hdA, hmaxA⟩ := maximal_bad BadA ha
  obtain ⟨DB, hDB, hdB, hmaxB⟩ := maximal_bad BadB hb
  refine ⟨DA.biUnion id ∪ DB.biUnion id, ?_, ?_⟩
  · apply (mass_union_le μ hμ _ _).trans
    rw [mass_disjoint_union μ DA hdA, mass_disjoint_union μ DB hdB]
    exact add_le_add (hA DA hdA hDA) (hB DB hdB hDB)
  · intro S h
    exact ⟨hmaxA S (h.mono_right subset_union_left),
      hmaxB S (h.mono_right subset_union_right)⟩

end Papers.LowTotalDegree.BCSHalting.WeightedCutExceptions
