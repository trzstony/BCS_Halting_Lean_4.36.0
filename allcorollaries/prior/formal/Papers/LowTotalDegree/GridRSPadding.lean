module

public import Papers.LowTotalDegree.GridTensorGroups
public import Papers.LowTotalDegree.GridDecode
import Mathlib.Tactic

/-! Padding by unused coordinates, with actual uniform-grid measures. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {I J A S : Type} [DecidableEq I] [DecidableEq J]

def padded (f : (I → A) → S) (x : I ⊕ J → A) : S := f (x ∘ Sum.inl)

def slice (g : (I ⊕ J → A) → S) (y : J → A) (x : I → A) : S :=
  g ((Equiv.sumArrowEquivProdArrow I J A).symm (x, y))

theorem padded_update_left (f : (I → A) → S) (x : I ⊕ J → A) (i : I) (a : A) :
    padded f (update x (Sum.inl i) a) = f (update (x ∘ Sum.inl) i a) := by
  unfold padded
  apply congrArg f
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.comp_def, update_of_ne h]

theorem padded_update_right (f : (I → A) → S) (x : I ⊕ J → A) (j : J) (a : A) :
    padded f (update x (Sum.inr j) a) = padded f x := by
  unfold padded
  apply congrArg f
  funext i
  simp

theorem slice_update (g : (I ⊕ J → A) → S) (y : J → A) (x : I → A) (i : I) (a : A) :
    slice g y (update x i a) =
      g (update ((Equiv.sumArrowEquivProdArrow I J A).symm (x, y)) (Sum.inl i) a) := by
  unfold slice
  apply congrArg g
  funext z
  cases z with
  | inl l =>
    by_cases h : l = i
    · subst l; simp
    · simp [update_of_ne h]
  | inr l => simp

theorem slice_tensor {K : Type} [Field K] (C : Submodule K (A → K))
    (g : (I ⊕ J → A) → K) (hg : g ∈ tensorGridSubmodule C (I ⊕ J)) (y : J → A) :
    slice g y ∈ tensorGridSubmodule C I := by
  intro i x
  simpa only [slice_update] using hg (Sum.inl i) ((Equiv.sumArrowEquivProdArrow I J A).symm (x, y))

theorem padded_tensor {K : Type} [Field K] (C : Submodule K (A → K))
    (hC : ∀ a, (fun _ => a) ∈ C)
    (f : (I → A) → K) (hf : f ∈ tensorGridSubmodule C I) :
    padded (J := J) f ∈ tensorGridSubmodule C (I ⊕ J) := by
  intro i x
  cases i with
  | inl i => simpa only [padded_update_left] using hf i (x ∘ Sum.inl)
  | inr j => simpa only [padded_update_right] using hC (padded f x)

variable [Fintype I] [Fintype J] [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem padded_distance (f : (I → A) → S) (g : (I ⊕ J → A) → S) :
    distance (padded f) g = 𝔼 y : J → A, distance f (slice g y) := by
  classical
  let e : (I ⊕ J → A) ≃ (J → A) × (I → A) :=
    (Equiv.sumArrowEquivProdArrow I J A).trans (Equiv.prodComm _ _)
  unfold distance
  rw [← Finset.expect_product', Finset.univ_product_univ]
  apply Fintype.expect_equiv e
  intro x
  change mismatch (padded f x) (g x) =
    mismatch (f (x ∘ Sum.inl)) (g ((Equiv.sumArrowEquivProdArrow I J A).symm
      ((Equiv.sumArrowEquivProdArrow I J A) x)))
  rw [Equiv.symm_apply_apply]
  rfl

theorem padded_slice_no_worse {K : Type} [Field K] (C : Submodule K (A → K))
    (f : (I → A) → K) (g : (I ⊕ J → A) → K)
    (hg : g ∈ tensorGridSubmodule C (I ⊕ J)) :
    ∃ w ∈ tensorGridSubmodule C I, distance f w ≤ distance (padded f) g := by
  classical
  let a (y : J → A) := distance f (slice g y)
  obtain ⟨y, _, hy⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (univ : Finset (J → A)).Nonempty) a
  refine ⟨slice g y, slice_tensor C g hg y, ?_⟩
  calc
    a y = univ.inf' (Finset.univ_nonempty : (univ : Finset (J → A)).Nonempty) a := hy.symm
    _ ≤ 𝔼 z : J → A, a z := by
      let m := univ.inf' (Finset.univ_nonempty : (univ : Finset (J → A)).Nonempty) a
      calc
        m = 𝔼 _z : J → A, m := (Fintype.expect_const (ι := J → A) m).symm
        _ ≤ _ := expect_le_expect fun z _ => inf'_le _ (mem_univ z)
    _ = _ := (padded_distance f g).symm

end Papers.LowTotalDegree.Grid
