module
public import Papers.LowTotalDegree.BCSHalting.WeightedCutGreedy
import Mathlib.Tactic

/-! Iterate the manuscript's exact minimum-mass split. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedCutIteration
open Finset WeightedCutGreedy
variable {X : Type} [DecidableEq X]

def Expands (μ : X → ℝ) (boundary : Finset X → ℝ) (c : ℝ) (B : Finset X) : Prop :=
  ∀ T ⊆ B, 0 < mass μ T → mass μ T ≤ mass μ B / 2 → c * mass μ T ≤ boundary T

theorem partition (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (boundary : Finset X → ℝ)
    (c α : ℝ) (hα : 0 ≤ α) (domain : Finset X)
    (hreplace : ∀ S ⊆ domain, 0 < mass μ S → boundary S < c * mass μ S →
      ∃ F, mass μ (S \ F) + mass μ (F \ S) ≤ 9 * mass μ S / 16 ∧
        boundary F ≤ α * mass μ S) :
    ∃ blocks cuts : List (Finset X),
      (cuts.map boundary).sum ≤ (16 * α / 7) * mass μ domain ∧
      blocks.Pairwise Disjoint ∧
      (∀ B ∈ blocks, B ⊆ domain ∧ Expands μ boundary c B) ∧
      (∀ x ∈ domain, ∃ B ∈ blocks, x ∈ B) ∧
      (∀ x ∈ domain, ∀ y ∈ domain, (∀ F ∈ cuts, x ∈ F ↔ y ∈ F) →
        ∃ B ∈ blocks, x ∈ B ∧ y ∈ B) := by
  classical
  suffices ∀ R ⊆ domain, ∃ blocks cuts : List (Finset X),
      (cuts.map boundary).sum ≤ (16 * α / 7) * mass μ R ∧
      blocks.Pairwise Disjoint ∧
      (∀ B ∈ blocks, B ⊆ R ∧ Expands μ boundary c B) ∧
      (∀ x ∈ R, ∃ B ∈ blocks, x ∈ B) ∧
      (∀ x ∈ R, ∀ y ∈ R, (∀ F ∈ cuts, x ∈ F ↔ y ∈ F) →
        ∃ B ∈ blocks, x ∈ B ∧ y ∈ B) from this domain Subset.rfl
  intro R
  induction R using Finset.strongInductionOn
  rename_i R ih
  intro hR
  by_cases hex : ∃ S ⊆ R, 0 < mass μ S ∧ boundary S < c * mass μ S
  · obtain ⟨S, hSR, F, hcost, hmassB, hpos, hexp⟩ :=
      exists_expanding_step μ hμ boundary c α R hex
        (fun S hS => hreplace S (hS.trans hR))
    let B := F ∩ R
    have hBR : B ⊆ R := inter_subset_right
    have hb : B.Nonempty := by
      by_contra! h
      change 0 < mass μ B at hpos
      simp [h, mass] at hpos
    obtain ⟨x0, hx0⟩ := hb
    have hsmall : R \ B ⊂ R := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨sdiff_subset, ?_⟩
      intro he
      have hx : x0 ∈ R \ B := by rw [he]; exact hBR hx0
      exact (mem_sdiff.mp hx).2 hx0
    obtain ⟨blocks, cuts, hbudget, hd, hbs, hc, hcuts⟩ :=
      ih (R \ B) hsmall (sdiff_subset.trans hR)
    refine ⟨B :: blocks, F :: cuts, ?_, List.pairwise_cons.mpr ⟨?_, hd⟩, ?_, ?_, ?_⟩
    · have hm : mass μ S ≤ (16 / 7) * mass μ B := by
        change 7 * mass μ S / 16 ≤ mass μ B at hmassB
        linarith
      have hbCost : boundary F ≤ (16 * α / 7) * mass μ B := by
        have hh := mul_le_mul_of_nonneg_left hm hα
        nlinarith only [hcost, hh]
      have hh := mass_split μ R B
      rw [inter_eq_right.mpr hBR] at hh
      simp only [List.map_cons, List.sum_cons]
      have combine := add_le_add hbCost hbudget
      rw [← mul_add, add_comm (mass μ B), hh] at combine
      exact combine
    · intro A hA
      exact Finset.disjoint_left.mpr (fun x hxb hxa =>
        (mem_sdiff.mp ((hbs A hA).1 hxa)).2 hxb)
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | h
      · exact ⟨hBR, hexp⟩
      · exact ⟨(hbs A h).1.trans sdiff_subset, (hbs A h).2⟩
    · intro x hx
      by_cases hb' : x ∈ B
      · exact ⟨B, by simp, hb'⟩
      · obtain ⟨A, hA, hxA⟩ := hc x (mem_sdiff.mpr ⟨hx, hb'⟩)
        exact ⟨A, List.mem_cons_of_mem _ hA, hxA⟩
    · intro x hx y hy hsame
      have he := hsame F (by simp)
      by_cases hxF : x ∈ F
      · exact ⟨B, by simp, mem_inter.mpr ⟨hxF, hx⟩, mem_inter.mpr ⟨he.mp hxF, hy⟩⟩
      · have hx' : x ∈ R \ B := mem_sdiff.mpr ⟨hx, fun hh => hxF (mem_inter.mp hh).1⟩
        have hy' : y ∈ R \ B := mem_sdiff.mpr
          ⟨hy, fun hh => hxF (he.mpr (mem_inter.mp hh).1)⟩
        obtain ⟨A, hA, hxA, hyA⟩ := hcuts x hx' y hy'
          (fun C hC => hsame C (List.mem_cons_of_mem _ hC))
        exact ⟨A, List.mem_cons_of_mem _ hA, hxA, hyA⟩
  · refine ⟨[R], [], ?_, by simp, ?_, ?_, ?_⟩
    · simp only [List.map_nil, List.sum_nil]
      exact mul_nonneg (by positivity) (sum_nonneg (fun x _ => hμ x))
    · intro A hA
      have h : A = R := List.mem_singleton.mp hA
      subst A
      refine ⟨Subset.rfl, ?_⟩
      intro T hT hp _
      exact le_of_not_gt (fun hb => hex ⟨T, hT, hp, hb⟩)
    · intro x hx
      exact ⟨R, by simp, hx⟩
    · intro x hx y hy _
      exact ⟨R, by simp, hx, hy⟩

end Papers.LowTotalDegree.BCSHalting.WeightedCutIteration
