module
public import Papers.LowTotalDegree.BCSHalting.WeightedCutBoundary
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! The greedy minimum-mass step in the manuscript's weighted partition.
The approximation theorem supplying the replacing cut is a separate input. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedCutGreedy
open Finset
open scoped BigOperators
variable {X : Type} [DecidableEq X]

noncomputable def mass (μ : X → ℝ) (S : Finset X) : ℝ := ∑ x ∈ S, μ x

omit [DecidableEq X] in
theorem mass_mono (μ : X → ℝ) (h : ∀ x, 0 ≤ μ x) {S T : Finset X} (hst : S ⊆ T) :
    mass μ S ≤ mass μ T := by
  exact sum_le_sum_of_subset_of_nonneg hst (fun x _ _ => h x)

theorem mass_split (μ : X → ℝ) (S T : Finset X) :
    mass μ (S \ T) + mass μ (S ∩ T) = mass μ S := by
  have he : S \ (S ∩ T) = S \ T := by
    ext x
    simp
  unfold mass
  rw [← he]
  exact sum_sdiff inter_subset_left

theorem exists_expanding_step (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (boundary : Finset X → ℝ) (c α : ℝ) (R : Finset X)
    (hex : ∃ S ⊆ R, 0 < mass μ S ∧ boundary S < c * mass μ S)
    (hreplace : ∀ S ⊆ R, 0 < mass μ S → boundary S < c * mass μ S →
      ∃ F, mass μ (S \ F) + mass μ (F \ S) ≤ 9 * mass μ S / 16 ∧
        boundary F ≤ α * mass μ S) :
    ∃ S ⊆ R, ∃ F, boundary F ≤ α * mass μ S ∧
      7 * mass μ S / 16 ≤ mass μ (F ∩ R) ∧ 0 < mass μ (F ∩ R) ∧
      ∀ T ⊆ F ∩ R, 0 < mass μ T → mass μ T ≤ mass μ (F ∩ R) / 2 →
        c * mass μ T ≤ boundary T := by
  classical
  let good := R.powerset.filter (fun S => 0 < mass μ S ∧ boundary S < c * mass μ S)
  have hgood (S : Finset X) :
      S ∈ good ↔ S ⊆ R ∧ 0 < mass μ S ∧ boundary S < c * mass μ S := by
    simp [good]
  have hne : good.Nonempty := by
    obtain ⟨S, hSR, hp, hb⟩ := hex
    exact ⟨S, (hgood S).mpr ⟨hSR, hp, hb⟩⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image good (mass μ) hne
  obtain ⟨hSR, hp, hb⟩ := (hgood S).mp hS
  obtain ⟨F, hd, hcost⟩ := hreplace S hSR hp hb
  have hn (V : Finset X) : 0 ≤ mass μ V := sum_nonneg (fun x _ => hμ x)
  have hlo : mass μ S - (mass μ (S \ F) + mass μ (F \ S)) ≤ mass μ (F ∩ R) := by
    have hSF : S ∩ F ⊆ F ∩ R := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).2, hSR (mem_inter.mp hx).1⟩
    linarith [mass_mono μ hμ hSF, mass_split μ S F, hn (F \ S)]
  have hhi : mass μ (F ∩ R) ≤ mass μ S + (mass μ (S \ F) + mass μ (F \ S)) := by
    linarith [mass_mono μ hμ (inter_subset_left : F ∩ R ⊆ F),
      mass_mono μ hμ (inter_subset_right : F ∩ S ⊆ S), mass_split μ F S, hn (S \ F)]
  obtain ⟨hloB, _, hltB⟩ := WeightedCutBoundary.replacement_mass _ _ _ hp hlo hhi hd
  refine ⟨S, hSR, F, hcost, hloB, by linarith, ?_⟩
  intro T hT hpT hmT
  by_contra! hc
  exact (not_le_of_gt (hmT.trans_lt hltB)) <|
    hmin T ((hgood T).mpr ⟨hT.trans inter_subset_right, hpT, hc⟩)

end Papers.LowTotalDegree.BCSHalting.WeightedCutGreedy
