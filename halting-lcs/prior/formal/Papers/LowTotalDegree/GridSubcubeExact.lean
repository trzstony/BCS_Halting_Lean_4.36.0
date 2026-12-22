module

public import Papers.LowTotalDegree.GridJNVWYVerifierLaw
import Mathlib.Tactic

/-! The masked full-grid sampling program is exactly the conditional
product law on the chosen subcube, including degenerate alphabets. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset
open scoped BigOperators

variable {F : Type} {m : ℕ}

abbrev JNVWYFree (j : Fin m) := {i : Fin m // i.val + j.val < m}
abbrev JNVWYFixed (j : Fin m) := {i : Fin m // ¬ i.val + j.val < m}

def jnvwyMergeCoordinates (j : Fin m) (z : JNVWYFixed j → F) (x : JNVWYFree j → F) :
    Point m F := fun i => if h : i.val + j.val < m then x ⟨i,h⟩ else z ⟨i,h⟩

def jnvwySplitCoordinates (j : Fin m) :
    Point m F ≃ ((JNVWYFixed j → F) × (JNVWYFree j → F)) where
  toFun x := (fun i => x i.val, fun i => x i.val)
  invFun x := jnvwyMergeCoordinates j x.1 x.2
  left_inv x := by
    funext i
    change jnvwyMergeCoordinates j (fun k => x k.val) (fun k => x k.val) i = x i
    unfold jnvwyMergeCoordinates
    split <;> rfl
  right_inv x := by
    apply Prod.ext <;> funext i
    · change jnvwyMergeCoordinates j x.1 x.2 i.val = x.1 i
      simp only [jnvwyMergeCoordinates, dite_eq_right i.property, Subtype.eta]
    · change jnvwyMergeCoordinates j x.1 x.2 i.val = x.2 i
      simp only [jnvwyMergeCoordinates, dite_eq_left i.property, Subtype.eta]

theorem jnvwyMask_eq_merge (j : Fin m) (z x : Point m F) :
    jnvwySubcubePoint j z x =
      jnvwyMergeCoordinates j (jnvwySplitCoordinates j z).1 (jnvwySplitCoordinates j x).2 := by
  funext i
  change (if i.val + j.val < m then x i else z i) =
    jnvwyMergeCoordinates j (fun k => z k.val) (fun k => x k.val) i
  by_cases h : i.val + j.val < m <;> simp [jnvwyMergeCoordinates, h]

variable [Fintype F] [Nonempty F]

theorem jnvwyExpect_free (j : Fin m) (g : (JNVWYFree j → F) → ℝ) :
    (𝔼 x : Point m F, g (jnvwySplitCoordinates j x).2) = 𝔼 x, g x := by
  calc
    _ = 𝔼 y : (JNVWYFixed j → F) × (JNVWYFree j → F), g y.2 :=
      Fintype.expect_equiv (jnvwySplitCoordinates j) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.expect_prod_type]
      change (𝔼 _ : JNVWYFixed j → F, 𝔼 y : JNVWYFree j → F, g y) = _
      exact Fintype.expect_const (ι := JNVWYFixed j → F) (𝔼 y : JNVWYFree j → F, g y)

theorem jnvwyExpect_fixed (j : Fin m) (g : (JNVWYFixed j → F) → ℝ) :
    (𝔼 x : Point m F, g (jnvwySplitCoordinates j x).1) = 𝔼 x, g x := by
  calc
    _ = 𝔼 y : (JNVWYFixed j → F) × (JNVWYFree j → F), g y.1 :=
      Fintype.expect_equiv (jnvwySplitCoordinates j) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.expect_prod_type]
      refine expect_congr rfl fun z _ => ?_
      change (𝔼 _ : JNVWYFree j → F, g z) = g z
      exact Fintype.expect_const (ι := JNVWYFree j → F) (g z)

set_option maxHeartbeats 750000 in
-- Typed conditional means are compared one coordinate family at a time.
theorem jnvwySubcubeMean_conditional_product (j : Fin m) (f : OrderedPoints m F → ℝ) :
    jnvwySubcubeMean j f =
      𝔼 z : JNVWYFixed j → F, 𝔼 x : JNVWYFree j → F, 𝔼 y : JNVWYFree j → F,
        f (jnvwyMergeCoordinates j z x, jnvwyMergeCoordinates j z y) := by
  unfold jnvwySubcubeMean
  simp_rw [jnvwyMask_eq_merge]
  calc
    _ = 𝔼 z : Point m F, 𝔼 x : Point m F, 𝔼 y : JNVWYFree j → F,
        f (jnvwyMergeCoordinates j (jnvwySplitCoordinates j z).1 (jnvwySplitCoordinates j x).2,
          jnvwyMergeCoordinates j (jnvwySplitCoordinates j z).1 y) :=
      expect_congr rfl fun z _ => expect_congr rfl fun x _ =>
        jnvwyExpect_free j (fun y => f
          (jnvwyMergeCoordinates j (jnvwySplitCoordinates j z).1 (jnvwySplitCoordinates j x).2,
            jnvwyMergeCoordinates j (jnvwySplitCoordinates j z).1 y))
    _ = 𝔼 z : Point m F, 𝔼 x : JNVWYFree j → F, 𝔼 y : JNVWYFree j → F,
        f (jnvwyMergeCoordinates j (jnvwySplitCoordinates j z).1 x,
          jnvwyMergeCoordinates j (jnvwySplitCoordinates j z).1 y) :=
      expect_congr rfl fun z _ => jnvwyExpect_free j (fun x => 𝔼 y : JNVWYFree j → F,
        f (jnvwyMergeCoordinates j (jnvwySplitCoordinates j z).1 x,
          jnvwyMergeCoordinates j (jnvwySplitCoordinates j z).1 y))
    _ = _ := jnvwyExpect_fixed j (fun z => 𝔼 x : JNVWYFree j → F, 𝔼 y : JNVWYFree j → F,
      f (jnvwyMergeCoordinates j z x, jnvwyMergeCoordinates j z y))

end Papers.LowTotalDegree.Grid
