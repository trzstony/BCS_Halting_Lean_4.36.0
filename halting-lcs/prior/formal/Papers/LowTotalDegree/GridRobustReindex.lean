module

public import Papers.LowTotalDegree.GridRobustPaddingTransfer
import Mathlib.Tactic

/-! Coordinate regrouping and dyadic padding use the same uniform
axis distance because a coordinate equivalence only relabels tests. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Function Finset
open scoped BigOperators

variable {I J A K : Type} [DecidableEq I] [DecidableEq J] [Field K]

def reindexGrid (e : I ≃ J) (x : J → A) : I → A := x ∘ e

def reindexGridEquiv (e : I ≃ J) : (J → A) ≃ (I → A) where
  toFun := reindexGrid e
  invFun := reindexGrid e.symm
  left_inv x := by funext j; simp [reindexGrid, Function.comp_def]
  right_inv x := by funext i; simp [reindexGrid, Function.comp_def]

theorem reindexGrid_update (e : I ≃ J) (x : J → A) (i : I) (a : A) :
    reindexGrid e (update x (e i) a) = update (reindexGrid e x) i a := by
  funext j
  by_cases h : j = i
  · subst j; simp [reindexGrid, Function.comp_def]
  · have hn : e j ≠ e i := fun he => h (e.injective he)
    simp [reindexGrid, Function.comp_def, update_of_ne h, update_of_ne hn]

theorem tensor_reindex (C : Submodule K (A → K)) (e : I ≃ J)
    (f : (I → A) → K) (hf : f ∈ tensorGridSubmodule C I) :
    (f ∘ reindexGrid e) ∈ tensorGridSubmodule C J := by
  intro j x
  obtain ⟨i, rfl⟩ := e.surjective j
  simpa only [Function.comp_apply, reindexGrid_update] using hf i (reindexGrid e x)

variable [Fintype I] [Fintype J] [Fintype A] [Nonempty A]

omit [Field K] [Nonempty A] in
theorem axisLoss_reindex (e : I ≃ J) (code : Finset (A → K)) (hcode : code.Nonempty)
    (f : (I → A) → K) (i : I) :
    axisLossAt code hcode (f ∘ reindexGrid e) (e i) = axisLossAt code hcode f i := by
  unfold axisLossAt
  apply Fintype.expect_equiv (reindexGridEquiv e)
  intro x
  simp only [Function.comp_apply, reindexGrid_update]
  rfl

omit [Field K] [Nonempty A] in
theorem mean_axisLoss_reindex (e : I ≃ J) (code : Finset (A → K)) (hcode : code.Nonempty)
    (f : (I → A) → K) :
    (𝔼 j : J, axisLossAt code hcode (f ∘ reindexGrid e) j) =
      𝔼 i : I, axisLossAt code hcode f i := by
  apply Fintype.expect_equiv e.symm
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  simpa only [Equiv.symm_apply_apply] using axisLoss_reindex e code hcode f i

omit [Nonempty A] in
theorem uniform_robustness_reindex (e : I ≃ J) (C : Submodule K (A → K))
    (code : Finset (A → K)) (hcode : code.Nonempty) (R : ℝ) :
    UniformRobustness C code hcode I R ↔ UniformRobustness C code hcode J R := by
  have hTrans {X Y : Type} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
      (e' : X ≃ Y) (h : UniformRobustness C code hcode X R) :
      UniformRobustness C code hcode Y R := by
    intro f
    obtain ⟨v, hv, hd⟩ := h (f ∘ reindexGrid e'.symm)
    refine ⟨v ∘ reindexGrid e', tensor_reindex C e' v hv, ?_⟩
    rw [mean_axisLoss_reindex e'.symm code hcode f] at hd
    have he : distance f (v ∘ reindexGrid e') = distance (f ∘ reindexGrid e'.symm) v := by
      unfold distance
      apply Fintype.expect_equiv (reindexGridEquiv e')
      intro x
      congr 1
      exact congrArg f ((reindexGridEquiv e').symm_apply_apply x).symm
    exact he.symm ▸ hd
  exact ⟨hTrans e, hTrans e.symm⟩

end Papers.LowTotalDegree.Grid
