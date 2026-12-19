module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! The finite matching deletion in ALT (5.5). An oriented edge is enough
to choose a rectangular witness. Maximal disjoint endpoints hit all bad
rectangles and each discarded vertex is counted exactly once. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTReconstructMatching

open Finset

variable {J : Type} [DecidableEq J]

def endpoints (e : J × J) : Finset J := {e.1, e.2}

def covered (M : Finset (J × J)) : Finset J := M.biUnion endpoints

def Matching (Bad : J → J → Prop) (M : Finset (J × J)) : Prop :=
  (∀ e ∈ M, e.1 ≠ e.2 ∧ Bad e.1 e.2) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (endpoints e) (endpoints f)

theorem endpoints_disjoint_of_uncovered (M : Finset (J × J)) {i j : J}
    (hi : i ∉ covered M) (hj : j ∉ covered M) (e : J × J) (he : e ∈ M) :
    Disjoint (endpoints (i, j)) (endpoints e) := by
  rw [Finset.disjoint_left]
  intro x hx he'
  have hx' : x = i ∨ x = j := by simpa only [endpoints, mem_insert, mem_singleton] using hx
  have hh : x ∈ covered M := mem_biUnion.mpr ⟨e, he, he'⟩
  rcases hx' with rfl | rfl
  · exact hi hh
  · exact hj hh

theorem maximal_bad_matching [Finite J] (Bad : J → J → Prop) (hI : ∀ i, ¬Bad i i) :
    ∃ M : Finset (J × J), Matching Bad M ∧
      ∀ i j, Bad i j → i ∈ covered M ∨ j ∈ covered M := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  let F : Finset (Finset (J × J)) := Finset.univ.filter (Matching Bad)
  have h₀ : (∅ : Finset (J × J)) ∈ F := by simp [F, Matching]
  obtain ⟨M, hMF, hMax⟩ := exists_max_image F Finset.card ⟨∅, h₀⟩
  have hM : Matching Bad M := (mem_filter.mp hMF).2
  refine ⟨M, hM, fun i j hBad => ?_⟩
  by_contra! hN
  have hij : i ≠ j := by rintro rfl; exact hI i hBad
  have he : (i, j) ∉ M := by
    intro hm
    apply hN.1
    exact mem_biUnion.mpr ⟨(i, j), hm, by simp [endpoints]⟩
  have hPlus : Matching Bad (insert (i, j) M) := by
    constructor
    · intro e hE
      rcases mem_insert.mp hE with rfl | hE
      · exact ⟨hij, hBad⟩
      · exact hM.1 e hE
    · intro e hE f hF hne
      rcases mem_insert.mp hE with rfl | hE
      · rcases mem_insert.mp hF with rfl | hF
        · exact (hne rfl).elim
        · exact endpoints_disjoint_of_uncovered M hN.1 hN.2 f hF
      · rcases mem_insert.mp hF with rfl | hF
        · exact (endpoints_disjoint_of_uncovered M hN.1 hN.2 e hE).symm
        · exact hM.2 e hE f hF hne
  have h := hMax (insert (i, j) M) (mem_filter.mpr ⟨Finset.mem_univ _, hPlus⟩)
  rw [card_insert_of_notMem he] at h
  omega

theorem covered_weight {Bad : J → J → Prop} (M : Finset (J × J)) (hM : Matching Bad M)
    (w : J → ℝ) :
    ∑ i ∈ covered M, w i = ∑ e ∈ M, (w e.1 + w e.2) := by
  unfold covered
  rw [Finset.sum_biUnion (fun e he f hf hne => hM.2 e he f hf hne)]
  apply Finset.sum_congr rfl
  intro e he
  rw [endpoints, Finset.sum_insert (by simpa only [mem_singleton] using (hM.1 e he).1),
    Finset.sum_singleton]

theorem covered_weight_le {Bad : J → J → Prop} (M : Finset (J × J)) (hM : Matching Bad M)
    (w : J → ℝ) (α B : ℝ) (hα : 0 < α)
    (hBudget : α * (∑ e ∈ M, max (w e.1) (w e.2)) ≤ B) :
    ∑ i ∈ covered M, w i ≤ 2 * B / α := by
  rw [covered_weight M hM]
  apply le_trans (b := 2 * (∑ e ∈ M, max (w e.1) (w e.2)))
  · rw [mul_sum]
    apply Finset.sum_le_sum
    intro e _
    exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm
  · apply (le_div_iff₀ hα).mpr
    calc
      _ = 2 * (α * (∑ e ∈ M, max (w e.1) (w e.2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (by norm_num)

end Papers.LowTotalDegree.BCSHalting.ALTReconstructMatching
