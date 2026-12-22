module

public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic

/-! Exact kernel extraction from the partial-sum checks of Halting-LCS.tex §3.
The checker-to-identities and robust soundness lemmas are separate. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCode

open scoped BigOperators

variable {A B : Type*} [Fintype A]

/-- Sum a function over the indicated coordinates, in the order in the list. -/
def sumCoords [DecidableEq B] {R : Type*} [AddCommMonoid R]
    (e : A → R) : List B → ((B → R) → R) → ((B → R) → R)
  | [], f => f
  | k :: ks, f => sumCoords e ks fun j => ∑ a, f (Function.update j k (e a))

theorem sumCoords_map_succ {R : Type*} [AddCommMonoid R] {m : ℕ}
    (e : A → R) (ks : List (Fin m)) (f : (Fin (m + 1) → R) → R)
    (r : R) (j : Fin m → R) :
    sumCoords e (ks.map Fin.succ) f (Fin.cons r j) =
      sumCoords e ks (fun z => f (Fin.cons r z)) j := by
  induction ks generalizing f with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, sumCoords]
    rw [ih]
    congr 1
    funext z
    simp only [← Fin.cons_update]

/-- The recursive coordinate substitutions in the paper give exactly one sum
over the complete grid, with no extra multiplicity in characteristic two. -/
theorem sumCoords_finRange {R : Type*} [AddCommMonoid R] (e : A → R) :
    ∀ {m : ℕ} (f : (Fin m → R) → R) (j : Fin m → R),
      sumCoords e (List.finRange m) f j = ∑ a : Fin m → A, f (e ∘ a) := by
  classical
  intro m
  induction m with
  | zero =>
    intro f j
    have he : ∀ a : Fin 0 → A, e ∘ a = j := fun a => Subsingleton.elim _ _
    simp [sumCoords, he]
  | succ m ih =>
    intro f j
    rw [← Fin.cons_self_tail j, List.finRange_succ]
    simp only [sumCoords]
    rw [sumCoords_map_succ, ih]
    simp only [Fin.update_cons_zero]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type
      (fun a : A × (Fin m → A) => f (Fin.cons (e a.1) (e ∘ a.2)))]
    apply Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => A)
    intro a
    congr 1
    ext z
    refine Fin.cases ?_ (fun z => ?_) z <;> simp

/-- Data of all accepted pointwise checks, separated from the probabilistic
argument that infers these identities from small rejection. -/
structure PartialChecks {m : ℕ} {F : Type*} [AddCommMonoid F]
    (e : A → F) (product : (Fin m → F) → F) where
  slice : ℕ → (Fin m → F) → F
  initial : slice 0 = product
  step : ∀ t (ht : t < m) z,
    slice (t + 1) z = ∑ a, slice t (Function.update z ⟨t, ht⟩ (e a))
  terminal : ∀ z, slice m z = 0

theorem sumCoords_list_append {R : Type*} [AddCommMonoid R] [DecidableEq B]
    (e : A → R) (xs ys : List B) (f : (B → R) → R) :
    sumCoords e (xs ++ ys) f = sumCoords e ys (sumCoords e xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.cons_append, sumCoords] using
      (ih (fun j => ∑ a, f (Function.update j x (e a))))

theorem partial_eq_sumCoords {m : ℕ} {F : Type*} [AddCommMonoid F]
    {e : A → F} {product : (Fin m → F) → F} (S : PartialChecks e product) :
    ∀ t, t ≤ m → S.slice t = sumCoords e ((List.finRange m).take t) product := by
  intro t
  induction t with
  | zero => exact fun _ => S.initial
  | succ t ih =>
    intro h
    have ht : t < m := by omega
    have hlen : t < (List.finRange m).length := by simpa using ht
    have htake : (List.finRange m).take (t + 1) =
        (List.finRange m).take t ++ [⟨t, ht⟩] := by
      rw [List.take_succ_eq_append_getElem hlen]
      simp
    rw [htake, sumCoords_list_append, ← ih (by omega)]
    funext z
    exact S.step t ht z

/-- If all the partial-sum checks hold, the sum of the first slice on the
entire specified grid vanishes. -/
theorem accepted_full_sum_zero {m : ℕ} {F : Type*} [AddCommMonoid F]
    {e : A → F} {product : (Fin m → F) → F} (S : PartialChecks e product)
    (z : Fin m → F) : (∑ a : Fin m → A, product (e ∘ a)) = 0 := by
  rw [← sumCoords_finRange e product z,
    ← show S.slice m = sumCoords e (List.finRange m) product by
      simpa [List.take_of_length_le] using partial_eq_sumCoords S m (by omega)]
  exact S.terminal z

section BinaryKernel

variable {I J F : Type*} [Fintype J] [Field F] [Algebra (ZMod 2) F]

/-- Read a binary kernel equation with a binary-linear functional after
checking the same equation in the extension field. -/
theorem binary_kernel_of_field_kernel (M : I → J → ZMod 2)
    (X : J → F) (lambda : F →ₗ[ZMod 2] ZMod 2)
    (hfield : ∀ i, (∑ a, algebraMap (ZMod 2) F (M i a) * X a) = 0) :
    ∀ i, (∑ a, M i a * lambda (X a)) = 0 := by
  intro i
  have h := congrArg lambda (hfield i)
  simpa only [map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul, map_zero] using h

/-- Exact output of the algebraic part of §3. The initial slice is the
product of the interpolated parity matrix and the input slice. The *actual*
designated columns are reindexed and all padded columns vanish. -/
theorem binary_kernel_of_partial_checks {m : ℕ} (e : A → F)
    (M : I → J → ZMod 2) (col : J ↪ (Fin m → A))
    (row : I → (Fin m → F)) (ext : (Fin m → F) → (Fin m → F) → F)
    (X : (Fin m → F) → F) (lambda : F →ₗ[ZMod 2] ZMod 2)
    (check : ∀ i, PartialChecks e (fun z => ext (row i) z * X z))
    (hdata : ∀ i a, ext (row i) (e ∘ col a) = algebraMap (ZMod 2) F (M i a))
    (hpad : ∀ i b, b ∉ Set.range col → ext (row i) (e ∘ b) = 0) :
    ∀ i, (∑ a, M i a * lambda (X (e ∘ col a))) = 0 := by
  classical
  apply binary_kernel_of_field_kernel
  intro i
  let g (b : Fin m → A) : F := ext (row i) (e ∘ b) * X (e ∘ b)
  have hreindex : (∑ a, g (col a)) = ∑ b, g b := by
    rw [← Finset.sum_map]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    have hb' : b ∉ Set.range col := by
      rintro ⟨a, rfl⟩
      exact hb (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    simp [g, hpad _ _ hb']
  calc
    (∑ a, algebraMap (ZMod 2) F (M i a) * X (e ∘ col a))
      = ∑ a, g (col a) := by simp [g, hdata]
    _ = ∑ b, g b := hreindex
    _ = 0 := accepted_full_sum_zero (check i) 0

end BinaryKernel

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCode
