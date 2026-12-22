module

public import Papers.LowTotalDegree.GridGeometry
import Mathlib.Tactic

/-! Actual hyperplane sampling as a product of the fixed coordinate
and the free coordinates, without a resampling approximation. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Function Finset
open scoped BigOperators

variable {D A S : Type} [DecidableEq D]
abbrev FreeDirections (i : D) := {j : D // j ≠ i}

def restrictFree (i : D) (x : D → A) : FreeDirections i → A := fun j => x j.val

def insertCoordinate (i : D) (a : A) (x : FreeDirections i → A) : D → A :=
  fun k => if h : k = i then a else x ⟨k, h⟩

theorem insert_fixed (i : D) (a : A) (x : FreeDirections i → A) :
    insertCoordinate i a x i = a := by simp [insertCoordinate]

theorem restrict_insert (i : D) (a : A) (x : FreeDirections i → A) :
    restrictFree i (insertCoordinate i a x) = x := by
  funext j
  simp only [restrictFree, insertCoordinate, dite_eq_right j.property]

theorem insert_restrict (i : D) (a : A) (x : D → A) :
    insertCoordinate i a (restrictFree i x) = update x i a := by
  funext j
  by_cases h : j = i
  · subst j
    simp [insertCoordinate]
  · simp [insertCoordinate, restrictFree, h]

theorem restrict_update_free (i : D) (x : D → A) (j : FreeDirections i) (a : A) :
    restrictFree i (update x j.val a) = update (restrictFree i x) j a := by
  funext l
  by_cases e : l = j
  · subst l
    simp [restrictFree]
  · have hv : l.val ≠ j.val := fun h => e (Subtype.ext h)
    simp [restrictFree, update_of_ne hv, update_of_ne e]

theorem insert_update_free (i : D) (a : A) (x : FreeDirections i → A)
    (j : FreeDirections i) (b : A) :
    insertCoordinate i a (update x j b) = update (insertCoordinate i a x) j.val b := by
  funext l
  by_cases he : l = i
  · subst l
    have hne : i ≠ j.val := j.property.symm
    simp [insertCoordinate, update_of_ne hne]
  · by_cases hl : l = j.val
    · subst l
      simp only [insertCoordinate, dite_eq_right he, update_self, Subtype.eta]
    · have hsub : (⟨l, he⟩ : FreeDirections i) ≠ j := fun h => hl (congrArg Subtype.val h)
      simp [insertCoordinate, he, update_of_ne hl, update_of_ne hsub]

def splitCoordinate (i : D) : (D → A) ≃ A × (FreeDirections i → A) where
  toFun x := (x i, restrictFree i x)
  invFun p := insertCoordinate i p.1 p.2
  left_inv x := by
    change insertCoordinate i (x i) (restrictFree i x) = x
    rw [insert_restrict, update_eq_self]
  right_inv p := Prod.ext (insert_fixed _ _ _) (restrict_insert _ _ _)

variable [Fintype D] [Fintype A] [Nonempty A]

theorem expect_restrict (i : D) (f : (FreeDirections i → A) → ℝ) :
    (𝔼 x : D → A, f (restrictFree i x)) = 𝔼 y, f y := by
  classical
  calc
    _ = 𝔼 p : A × (FreeDirections i → A), f p.2 :=
      Fintype.expect_equiv (splitCoordinate i) _ _ fun _ => rfl
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      exact Fintype.expect_const (ι := A) (𝔼 y : FreeDirections i → A, f y)

def planeSlice (f : (D → A) → S) (i : D) (a : A) : (FreeDirections i → A) → S :=
  f ∘ insertCoordinate i a

theorem exact_plane_cost (i : D) (f : (D → A) → S) (v : (FreeDirections i → A) → S) (a : A) :
    (𝔼 x : D → A, mismatch (f (update x i a)) (v (restrictFree i x))) =
    distance (planeSlice f i a) v := by
  simp_rw [← insert_restrict i a]
  exact expect_restrict i (fun y => mismatch (f (insertCoordinate i a y)) (v y))

end Papers.LowTotalDegree.Grid
