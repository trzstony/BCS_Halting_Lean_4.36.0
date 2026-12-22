module
public import Papers.LowTotalDegree.BCSHalting.WeightedCutIteration
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Convert a greedy partition's list of cuts to a bound on crossing edges. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedCutGlobal
open scoped BigOperators
open Finset WeightedCutGreedy WeightedCutIteration WeightedCutBoundary
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

omit [Fintype X] [DecidableEq X] in
theorem sum_list_index (l : List (Finset X)) (f : Finset X → ℝ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_cons_zero,
      List.map_cons, List.sum_cons]
    change f a + (∑ i : Fin l.length, f (l.get i)) = _
    rw [ih]

def cutBits (R : Finset X) (x : X) : Bool := decide (x ∈ R)

omit [Fintype X] in
theorem cutBits_eq {R : Finset X} {x y : X} :
    cutBits R x = cutBits R y ↔ (x ∈ R ↔ y ∈ R) := by
  unfold cutBits
  simp

theorem sum_boundaries_le_of_list (w : X → X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (label : X → J) (cuts : List (Finset X))
    (hcover : ∀ x y, (∀ F ∈ cuts, x ∈ F ↔ y ∈ F) → label x = label y) :
    (∑ j, boundary w (fun x => decide (label x = j))) ≤
      2 * (cuts.map (fun F => boundary w (cutBits F))).sum := by
  rw [← sum_list_index]
  apply partition_boundary_le w hn hs label (fun i x => cutBits (cuts.get i) x)
  intro x y hxy
  by_contra! hsame
  apply hxy
  apply hcover x y
  intro F hF
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hF
  rw [← hi]
  exact cutBits_eq.mp (hsame i)


omit [Fintype X] [DecidableEq X] in
theorem block_index_unique (blocks : List (Finset X)) (hd : blocks.Pairwise Disjoint)
    {i j : Fin blocks.length} {x : X} (hi : x ∈ blocks.get i) (hj : x ∈ blocks.get j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (Finset.disjoint_left.mp ((List.pairwise_iff_get.mp hd) i j h) hi hj)
  · exact h
  · exact False.elim (Finset.disjoint_left.mp ((List.pairwise_iff_get.mp hd) j i h) hj hi)

/-- All vertices are assigned either to their unique greedy block or
to the single exceptional block; no uniform atom weights are used. -/
theorem exists_block_label (R : Finset X) (blocks : List (Finset X))
    (hd : blocks.Pairwise Disjoint)
    (hsub : ∀ B ∈ blocks, B ⊆ univ \ R)
    (hcov : ∀ x ∈ univ \ R, ∃ B ∈ blocks, x ∈ B) :
    ∃ label : X → Option (Fin blocks.length),
      (∀ x, label x = none ↔ x ∈ R) ∧
      ∀ x i, label x = some i ↔ x ∈ blocks.get i := by
  classical
  have hget (x : X) (hx : x ∉ R) : ∃ i : Fin blocks.length, x ∈ blocks.get i :=
    List.exists_mem_iff_get.mp (hcov x (by simp [hx]))
  let label (x : X) : Option (Fin blocks.length) :=
    if hx : x ∈ R then none else some (Classical.choose (hget x hx))
  refine ⟨label, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ R <;> simp [label, hx]
  · intro x i
    by_cases hx : x ∈ R
    · have hh : x ∉ blocks.get i := fun hm => (mem_sdiff.mp
        (hsub _ (List.get_mem _ _) hm)).2 hx
      simpa [label, hx] using hh
    · have hh := Classical.choose_spec (hget x hx)
      simp only [label, hx, dite_false, Option.some.injEq]
      exact ⟨fun he => he ▸ hh, fun hi => block_index_unique blocks hd hh hi⟩


theorem partition_with_boundary (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (w : X → X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (c α : ℝ) (hα : 0 ≤ α) (R : Finset X)
    (hreplace : ∀ S ⊆ univ \ R, 0 < mass μ S → boundary w (cutBits S) < c * mass μ S →
      ∃ F, mass μ (S \ F) + mass μ (F \ S) ≤ 9 * mass μ S / 16 ∧
        boundary w (cutBits F) ≤ α * mass μ S) :
    ∃ (blocks : List (Finset X)) (label : X → Option (Fin blocks.length)),
      (∀ x, label x = none ↔ x ∈ R) ∧
      (∀ x i, label x = some i ↔ x ∈ blocks.get i) ∧
      (∀ i, Expands μ (fun F => boundary w (cutBits F)) c (blocks.get i)) ∧
      (∑ j, boundary w (fun x => decide (label x = j))) ≤
        2 * boundary w (cutBits R) + (32 * α / 7) * mass μ (univ \ R) := by
  classical
  obtain ⟨blocks, cuts, hcost, hd, hbs, hcov, hcuts⟩ :=
    partition μ hμ (fun F => boundary w (cutBits F)) c α hα (univ \ R) hreplace
  obtain ⟨label, hnone, hsome⟩ := exists_block_label R blocks hd
    (fun B hB => (hbs B hB).1) hcov
  refine ⟨blocks, label, hnone, hsome, fun i => (hbs _ (List.get_mem _ _)).2, ?_⟩
  have hsep (x y : X) (h : ∀ F ∈ R :: cuts, x ∈ F ↔ y ∈ F) : label x = label y := by
    have hr := h R (by simp)
    by_cases hx : x ∈ R
    · rw [(hnone x).mpr hx, (hnone y).mpr (hr.mp hx)]
    · obtain ⟨B, hB, hxB, hyB⟩ := hcuts x (by simp [hx]) y
        (by simp [show y ∉ R from fun hy => hx (hr.mpr hy)])
        (fun F hF => h F (List.mem_cons_of_mem _ hF))
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hB
      rw [← hi] at hxB hyB
      rw [(hsome x i).mpr hxB, (hsome y i).mpr hyB]
  have hh := sum_boundaries_le_of_list w hn hs label (R :: cuts) hsep
  simp only [List.map_cons, List.sum_cons] at hh
  linarith only [hh, hcost]

end Papers.LowTotalDegree.BCSHalting.WeightedCutGlobal
