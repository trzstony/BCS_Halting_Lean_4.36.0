module

public import Papers.LowTotalDegree.GridCMSFace
import Mathlib.Tactic

/-! Exact face and intersection means for hyperplane robustness. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D F S : Type} [DecidableEq D] [Fintype D] [Fintype F] [Nonempty F]

omit [Fintype D] [Fintype F] [Nonempty F] in
/-- Split grid assignments into their fixed and free coordinates. -/
def gridFaceSplit (J : Finset D) :
    (D → F) ≃ ({i : D // i ∈ J} → F) × ({i : D // i ∉ J} → F) where
  toFun x := (fun i => x i.val, fun i => x i.val)
  invFun x i := if hi : i ∈ J then x.1 ⟨i,hi⟩ else x.2 ⟨i,hi⟩
  left_inv x := by funext i; by_cases hi : i ∈ J <;> simp [hi]
  right_inv := by
    intro x
    apply Prod.ext <;> funext i <;> simp [i.property]

/-- The projection of the uniform grid is uniform on the free coordinates. -/
theorem gridFace_expect (J : Finset D) (b : D → F) (f : (D → F) → ℝ) :
    (𝔼 x, f (gridFaceProject J b x)) = 𝔼 w : ({i : D // i ∉ J} → F), f (gridFacePoint J b w) := by
  calc
    _ = 𝔼 w : (({i : D // i ∈ J} → F) × ({i : D // i ∉ J} → F)),
        f (gridFacePoint J b w.2) := Fintype.expect_equiv (gridFaceSplit J) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.expect_prod_type]
      change (𝔼 _ : ({i : D // i ∈ J} → F), 𝔼 w, f (gridFacePoint J b w)) = _
      exact Fintype.expect_const _

omit [Fintype D] [Fintype F] [Nonempty F] in
theorem gridFace_insert (J : Finset D) (b x : D → F) (i : D) (a : F) :
    gridFaceProject (insert i J) (update b i a) x = update (gridFaceProject J b x) i a := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [gridFaceProject, gridFacePoint]
  · simp [gridFaceProject, gridFacePoint, hj]

omit [Fintype D] [Fintype F] [Nonempty F] in
theorem gridFaceProject_resample (J : Finset D) (b x : D → F) (i : D) (hi : i ∉ J) (a : F) :
    gridFaceProject J b (update x i a) = update (gridFaceProject J b x) i a := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [gridFaceProject, gridFacePoint, hi]
  · simp [gridFaceProject, gridFacePoint, update_of_ne hj]

/-- Slicing in any free coordinate and taking the uniform mean gives the
unchanged normalized face probability. -/
theorem gridFace_slice_expect (J : Finset D) (b : D → F) (f : (D → F) → ℝ)
    (i : D) (hi : i ∉ J) :
    (𝔼 x, f (gridFaceProject J b x)) =
      𝔼 a : F, 𝔼 x, f (gridFaceProject (insert i J) (update b i a) x) := by
  rw [← Fintype.expect_expect_update (fun x => f (gridFaceProject J b x)) i, expect_comm]
  exact expect_congr rfl fun a _ => expect_congr rfl fun x _ => by
    rw [gridFaceProject_resample J b x i hi a, gridFace_insert]

omit [Fintype D] [Fintype F] [Nonempty F] in
theorem gridFaceProject_eq_of_fixed (J : Finset D) (b x : D → F)
    (hx : ∀ i ∈ J, x i = b i) : gridFaceProject J b x = x := by
  funext i
  by_cases hi : i ∈ J
  · simpa [gridFaceProject, gridFacePoint, hi] using (hx i hi).symm
  · simp [gridFaceProject, gridFacePoint, hi]

set_option maxHeartbeats 350000 in
-- Lift the unchanged conditional law to the standard finite tensor grid.
open scoped Classical in
theorem gridFace_disagreement_ge (J : Finset D) (b : D → F) {C : Set (F → S)} {τ : ℝ}
    (hτ : 0 ≤ τ)
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → τ ≤ distance f g)
    (f g : (D → F) → S) (hf : faceLegal C J b f) (hg : faceLegal C J b g)
    (hne : ∃ x : D → F, (∀ i ∈ J, x i = b i) ∧ f x ≠ g x) :
    τ ^ Fintype.card {i : D // i ∉ J} ≤
      𝔼 x, mismatch (f (gridFaceProject J b x)) (g (gridFaceProject J b x)) := by
  let k := Fintype.card {i : D // i ∉ J}
  let e := (Fintype.equivFin {i : D // i ∉ J}).symm
  let E : Point k F ≃ ({i : D // i ∉ J} → F) := e.arrowCongr (Equiv.refl F)
  let fn (x : Point k F) := f (gridFacePoint J b (E x))
  let gn (x : Point k F) := g (gridFacePoint J b (E x))
  have hfn : IsTensorWord C fn := gridFacePoint_tensor J b hf e
  have hgn : IsTensorWord C gn := gridFacePoint_tensor J b hg e
  have hneq : fn ≠ gn := by
    obtain ⟨z,hz,he⟩ := hne
    intro hfg
    apply he
    rw [← gridFaceProject_eq_of_fixed J b z hz]
    have hh := congrFun hfg (E.symm (fun i => z i.val))
    simpa only [fn, gn, Equiv.apply_symm_apply, gridFaceProject] using hh
  have h := distance_tensor_ge (C := C) (α := 1 - τ) (by linarith : 0 ≤ 1 - (1 - τ))
    (fun f hf g hg hne => by simpa only [sub_sub_cancel] using hC f hf g hg hne) hfn hgn hneq
  rw [gridFace_expect J b (fun x => mismatch (f x) (g x))]
  have heq : distance fn gn =
      𝔼 w : ({i : D // i ∉ J} → F), mismatch (f (gridFacePoint J b w)) (g (gridFacePoint J b w)) :=
    Fintype.expect_equiv E _ _ fun _ => rfl
  rw [heq, sub_sub_cancel] at h
  exact h

end Papers.LowTotalDegree.Grid
