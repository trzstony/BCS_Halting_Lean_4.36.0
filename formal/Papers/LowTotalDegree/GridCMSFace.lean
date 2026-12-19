module

public import Papers.LowTotalDegree.GridCMSConflict
import Mathlib.Tactic

/-! Free-coordinate geometry for the intersections used by CMS. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D F S : Type} [DecidableEq D] [Fintype D] [Fintype F]

/-- Fixing the coordinates in J leaves a tensor grid on its complement. -/
def gridFacePoint (J : Finset D) (b : D → F)
    (x : {i : D // i ∉ J} → F) (i : D) : F :=
  if hi : i ∈ J then b i else x ⟨i,hi⟩

/-- Uniform projection from the full grid to the chosen face. -/
def gridFaceProject (J : Finset D) (b x : D → F) : D → F :=
  gridFacePoint J b (fun i => x i.val)

omit [Fintype D] [Fintype F] in
theorem gridFacePoint_fixed (J : Finset D) (b : D → F)
    (x : {i : D // i ∉ J} → F) (i : D) (hi : i ∈ J) :
    gridFacePoint J b x i = b i := by simp [gridFacePoint, hi]

omit [Fintype D] [Fintype F] in
theorem gridFacePoint_update (J : Finset D) (b : D → F)
    (x : {i : D // i ∉ J} → F) (i : {i : D // i ∉ J}) (a : F) :
    gridFacePoint J b (update x i a) = update (gridFacePoint J b x) i.val a := by
  funext k
  by_cases hk : k = i.val
  · subst k
    simp [gridFacePoint, i.property]
  · rw [update_of_ne hk]
    by_cases hJ : k ∈ J
    · simp [gridFacePoint, hJ]
    · simp only [gridFacePoint, dite_eq_right hJ]
      rw [update_of_ne (fun hh => hk (congrArg Subtype.val hh))]

/-- The given grid function is a tensor codeword along the free axes of
this face. Values outside the face are irrelevant. -/
def faceLegal (C : Set (F → S)) (J : Finset D) (b : D → F) (f : (D → F) → S) : Prop :=
  ∀ i (x : D → F), i ∉ J → (∀ j ∈ J, x j = b j) → (fun a => f (update x i a)) ∈ C

omit [Fintype D] [Fintype F] in
theorem planeLegal_face {C : Set (F → S)} (g : GridPlane D F → (D → F) → S)
    (hg : planeLegal C g) (h : GridPlane D F) (J : Finset D) (b : D → F)
    (hJ : h.1 ∈ J) (hb : b h.1 = h.2) : faceLegal C J b (g h) := by
  intro i x hi hx
  have hne : i ≠ h.1 := fun he => hi (he ▸ hJ)
  exact hg h i x hne ((hx h.1 hJ).trans hb)

omit [Fintype D] [Fintype F] in
theorem gridFacePoint_tensor {C : Set (F → S)} (J : Finset D) (b : D → F)
    {f : (D → F) → S} (hf : faceLegal C J b f) {k : ℕ}
    (e : Fin k ≃ {i : D // i ∉ J}) :
    IsTensorWord C (fun x => f (gridFacePoint J b (fun i => x (e.symm i)))) := by
  intro i x
  let y := gridFacePoint J b (fun j => x (e.symm j))
  have h := hf (e i).val y (e i).property
    (fun j hj => gridFacePoint_fixed J b _ j hj)
  convert h using 1
  funext a
  change f (gridFacePoint J b (fun j => update x i a (e.symm j))) =
    f (update y (e i).val a)
  have he : (fun j => update x i a (e.symm j)) = update (fun j => x (e.symm j)) (e i) a := by
    funext j
    by_cases hj : j = e i
    · subst j
      simp
    · have hn : e.symm j ≠ i := fun hh =>
        hj (e.symm.injective (hh.trans (e.symm_apply_apply i).symm))
      simp [update_of_ne hj, update_of_ne hn]
  rw [he, gridFacePoint_update]

end Papers.LowTotalDegree.Grid
