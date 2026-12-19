module
public import Papers.LowTotalDegree.BCSHalting.CenterExpandingPartitionSequence
public import Papers.LowTotalDegree.BCSHalting.CenterPartitionSupport
public import Papers.LowTotalDegree.BCSHalting.WeightedExpansionMasks
public import Papers.LowTotalDegree.BCSHalting.CenterPolarFixed
import Mathlib.Tactic

/-! Convert the weighted label partition to the actual matrix corner
partition, deleting zero-rank labels. Mass, boundary, and ordinary-block
expansion survive exactly. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterLiveExpandingPartition
open Matrix Finset CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized
open CenterPartitionSupport CenterExpandingPartitionSequence CenterPolarFixed
open UniformWordProjections CornerWordLocalEnvelope
open WeightedCutBoundary WeightedCutGlobal WeightedCutIteration
open WeightedAlmostErgodic WeightedExpansionMasks
open scoped Topology Matrix.Norms.Frobenius

variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Fintype S] [Nonempty S] [Nonempty n]
variable (A : Atoms J n)
variable (L : List (Finset J)) (label : J → Option (Fin L.length))

noncomputable instance decLive (y : Option (Fin L.length)) :
    Decidable (projection A label y ≠ 0) := Classical.propDecidable _

abbrev Labels := Live (projection A label)
abbrev mask (y : Labels A L label) : J → Bool := bits label y.val

omit [Nonempty n] in
theorem livePartition : Partition (fun y : Labels A L label => cutProj A (mask A L label y)) :=
  restrictPartition _ (partition A label)

theorem live_nonempty : Nonempty (Labels A L label) := by
  classical
  by_contra he
  let _ : IsEmpty (Labels A L label) := not_nonempty_iff.mp he
  have h := (livePartition A L label).sum_eq
  rw [sum_of_isEmpty] at h
  exact zero_ne_one h

omit [Nonempty n] in
theorem cut_mass_eq (b : J → Bool) : mass (cutProj A b) = cutMass (μ A) b := by
  rw [cutMass_normalized]
  rfl

omit [Nonempty n] in
theorem boundary_live_eq (U : S → unitary (Matrix n n ℂ)) :
    (∑ y : Labels A L label, boundary (w A U) (mask A L label y)) =
      ∑ y, boundary (w A U) (bits label y) := by
  refine sum_live (projection A label) (fun y => boundary (w A U) (bits label y)) ?_
  intro y hy
  have hb := boundary_le_mass A U (univ.filter (fun j => bits label y j = true))
  rw [bits_filter, ← cutMass_bits, bits_filter, ← cut_mass_eq] at hb
  change cutProj A (bits label y) = 0 at hy
  rw [hy] at hb
  have h : mass (0 : Matrix n n ℂ) = 0 := by simp [mass]
  rw [h] at hb
  exact le_antisymm hb (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    ite_nonneg (w_nonneg A U i j) le_rfl)

def exceptional : Finset (Labels A L label) := univ.filter (fun y => y.val = none)

omit [Nonempty n] in
theorem exception_mass (R : Finset J) (hR : ∀ j, label j = none ↔ j ∈ R) :
    WeightedCutGreedy.mass (fun y : Labels A L label => mass (cutProj A (mask A L label y)))
      (exceptional A L label) = WeightedCutGreedy.mass (μ A) R := by
  classical
  have hmask : bits label none = cutBits R := by
    funext j
    simp only [bits, cutBits, hR]
  have hval : mass (projection A label none) = WeightedCutGreedy.mass (μ A) R := by
    change mass (cutProj A (bits label none)) = _
    rw [cut_mass_eq, hmask, cutMass_bits]
  by_cases hz : projection A label none = 0
  · rw [hz, show mass (0 : Matrix n n ℂ) = 0 by simp [mass]] at hval
    rw [← hval]
    have he : exceptional A L label = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hnone : y.val = none := (mem_filter.mp hy).2
      exact y.property (by rw [hnone, hz])
    simp [he, WeightedCutGreedy.mass]
  · let y : Labels A L label := ⟨none, hz⟩
    have he : exceptional A L label = {y} := by
      ext z
      simp only [exceptional, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        exact Subtype.ext h
      · intro h
        exact congrArg Subtype.val h
    rw [he]
    rw [WeightedCutGreedy.mass, sum_singleton]
    exact hval

omit [Nonempty n] [Nonempty S] in
theorem expands_live (U : S → unitary (Matrix n n ℂ)) (c : ℝ)
    (hL : ∀ j x, label x = some j ↔ x ∈ L.get j)
    (hex : ∀ j, Expands (μ A) (fun F => boundary (w A U) (cutBits F)) c (L.get j))
    (y : Labels A L label) (hy : y ∉ exceptional A L label) :
    Expands (μ A) (fun F => boundary (w A U) (cutBits F)) c
      (univ.filter (fun j => mask A L label y j = true)) := by
  have hn : y.val ≠ none := fun h => hy (mem_filter.mpr ⟨mem_univ _, h⟩)
  obtain ⟨j, hj⟩ : ∃ j, y.val = some j := by
    cases h : y.val with
    | none => exact (hn h).elim
    | some j => exact ⟨j, rfl⟩
  have hB : univ.filter (fun j => mask A L label y j = true) = L.get j := by
    ext x
    simp [mask, bits, hj, hL j x]
  rw [hB]
  exact hex j

end Papers.LowTotalDegree.BCSHalting.CenterLiveExpandingPartition
