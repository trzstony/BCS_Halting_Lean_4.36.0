module

public import Papers.LowTotalDegree.GridCMSFaceProbability
import Mathlib.Tactic

/-! The normalized pair-overlap law for the inconsistency counting argument. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D F S : Type} [DecidableEq D] [Fintype D] [Fintype F] [Nonempty F]

omit [Fintype D] [Fintype F] [Nonempty F] in
def planeProject (h : GridPlane D F) (x : D → F) : D → F := update x h.1 h.2

omit [Fintype D] [Fintype F] [Nonempty F] in
def planeMeetProject (h k : GridPlane D F) (x : D → F) : D → F :=
  planeProject k (planeProject h x)

omit [Fintype D] [Fintype F] [Nonempty F] in
theorem planeMeetProject_comm {h k : GridPlane D F} (hne : h.1 ≠ k.1) (x : D → F) :
    planeMeetProject h k x = planeMeetProject k h x := by
  simpa only [planeMeetProject, planeProject] using update_comm hne h.2 k.2 x

omit [Fintype D] [Fintype F] [Nonempty F] in
theorem planeProject_eq_face (h : GridPlane D F) (x b : D → F) (hb : b h.1 = h.2) :
    planeProject h x = gridFaceProject {h.1} b x := by
  funext j
  by_cases hj : j = h.1
  · subst j
    simp [planeProject, gridFaceProject, gridFacePoint, hb]
  · simp [planeProject, gridFaceProject, gridFacePoint, hj]

omit [Fintype D] [Fintype F] [Nonempty F] in
theorem planeMeetProject_eq_face (h k : GridPlane D F) (x b : D → F)
    (hh : b h.1 = h.2) (hk : b k.1 = k.2) :
    planeMeetProject h k x = gridFaceProject {k.1,h.1} b x := by
  change update (planeProject h x) k.1 k.2 = _
  rw [planeProject_eq_face h x b hh, ← gridFace_insert, ← hk, update_eq_self]

/-- Slice a plane in any other direction. The first direction is never
re-sampled as a free one. -/
theorem plane_slice_expect (h : GridPlane D F) (i : D) (hi : i ≠ h.1) (f : (D → F) → ℝ) :
    (𝔼 x, f (planeProject h x)) =
      𝔼 a : F, 𝔼 x, f (planeMeetProject h (i,a) x) := by
  let b (j : D) := h.2
  have he (x : D → F) : planeProject h x = gridFaceProject {h.1} b x :=
    planeProject_eq_face _ _ _ rfl
  have hE (a : F) (x : D → F) :
      planeMeetProject h (i,a) x = gridFaceProject {i,h.1} (update b i a) x := by
    apply planeMeetProject_eq_face
    · rw [update_of_ne (Ne.symm hi)]
    · exact update_self _ _ _
  simp only [he, hE]
  exact gridFace_slice_expect {h.1} b f i (by simpa using hi)

set_option maxHeartbeats 350000 in
-- Convert the induced face to the standard uniform grid.
open scoped Classical in
/-- Every inconsistent pair disagrees on a relative tensor-code distance
on its actual intersection. -/
theorem plane_overlap_distance {C : Set (F → S)} {τ : ℝ}
    (hτ : 0 ≤ τ)
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → τ ≤ distance f g)
    (g : GridPlane D F → (D → F) → S) (hg : planeLegal C g)
    {h k : GridPlane D F} (he : planeConflict g h k) :
    τ ^ (Fintype.card D - 2) ≤
      𝔼 x, mismatch (g h (planeMeetProject h k x)) (g k (planeMeetProject h k x)) := by
  obtain ⟨hne, b, hb₀, hb₁, hb⟩ := he
  let J : Finset D := {k.1,h.1}
  have hh : faceLegal C J b (g h) := planeLegal_face g hg h J b (by simp [J]) hb₀
  have hk : faceLegal C J b (g k) := planeLegal_face g hg k J b (by simp [J]) hb₁
  have hc := gridFace_disagreement_ge J b hτ hC (g h) (g k) hh hk ⟨b, fun _ _ => rfl, hb⟩
  have hn : Fintype.card {i : D // i ∉ J} = Fintype.card D - 2 := by
    have ht : J.card = 2 := by simp [J, Ne.symm hne]
    rw [Fintype.card_subtype_compl (fun i : D => i ∈ J), Fintype.card_coe, ht]
  rw [hn] at hc
  have hp x : planeMeetProject h k x = gridFaceProject J b x :=
    planeMeetProject_eq_face _ _ _ _ hb₀ hb₁
  simpa only [hp] using hc

end Papers.LowTotalDegree.Grid
