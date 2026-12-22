module

public import Papers.LowTotalDegree.BCSHalting.ALTMatchedRectangleTest
import Mathlib.Tactic

/-! Assembling the uniform bad-edge witnesses into the finite deletion
estimate of ALT (5.5); the number of coordinate blocks is unrestricted. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualMatchingDeletion

open Matrix Finset UniformWordProjections ALTReconstructMatching ALTMatchedRectangleTest
open ALTSignedMatrixFamily
open scoped ComplexOrder Matrix.Norms.Frobenius

variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J] [DecidableEq J]
local notation "M" => Matrix d d ℂ

omit [DecidableEq J] in
theorem delete_bad_edges (P : J → M) (hP : Partition P) (Bad : J → J → Prop)
    (hI : ∀ i, ¬Bad i i) (K : M →ₗ[ℂ] M) (w : J → ℝ) (α β : ℝ) (hα : 0 < α)
    (hK : ∀ i j X, K (P i * X * P j) = P i * K X * P j)
    (hNorm : ∀ X, Contraction X → ‖K X‖ ^ 2 ≤ β)
    (hWitness : ∀ i j, Bad i j → ∃ X : M,
      Contraction X ∧ P i * X = X ∧ X * P j = X ∧
      α * max (w i) (w j) ≤ ‖K X‖ ^ 2) :
    ∃ deleted : Finset J, (∑ j ∈ deleted, w j) ≤ 2 * β / α ∧
      ∀ i j, Bad i j → i ∈ deleted ∨ j ∈ deleted := by
  classical
  obtain ⟨m, hm, hHits⟩ := maximal_bad_matching Bad hI
  let E := {e // e ∈ m}
  let l (e : E) : J := e.1.1
  let r (e : E) : J := e.1.2
  have hDiff {e f : E} (h : e ≠ f) : e.1 ≠ f.1 := fun he => h (Subtype.ext he)
  have hl : Function.Injective l := by
    intro e f hEq
    by_contra hne
    have hDisj := Finset.disjoint_left.mp (hm.2 e e.2 f f.2 (hDiff hne))
    apply hDisj (a := l e)
    · simp [endpoints, l]
    · rw [hEq]
      simp [endpoints, l]
  have hr : Function.Injective r := by
    intro e f hEq
    by_contra hne
    have hDisj := Finset.disjoint_left.mp (hm.2 e e.2 f f.2 (hDiff hne))
    apply hDisj (a := r e)
    · simp [endpoints, r]
    · rw [hEq]
      simp [endpoints, r]
  obtain ⟨X, hX⟩ := Classical.axiomOfChoice fun e : E =>
    hWitness (l e) (r e) (hm.1 e e.2).2
  have hLeft (e : E) : P (l e) * K (X e) = K (X e) := by
    have h := hK (l e) (r e) (X e)
    rw [(hX e).2.1, (hX e).2.2.1] at h
    calc
      _ = P (l e) * (P (l e) * K (X e) * P (r e)) := congrArg (P (l e) * ·) h
      _ = P (l e) * K (X e) * P (r e) := by
        rw [← Matrix.mul_assoc (P (l e)) (P (l e) * K (X e)), ← Matrix.mul_assoc, hP.idem]
      _ = _ := h.symm
  have hTest := rectangle_sum_contracts hP l r hl hr X (fun e => (hX e).1)
    (fun e => (hX e).2.1) (fun e => (hX e).2.2.1)
  have hGlobal := hNorm (∑ e, X e) hTest
  rw [map_sum, rectangle_sum_exact_error hP l hl _ hLeft] at hGlobal
  have hBudget : α * (∑ e ∈ m, max (w e.1) (w e.2)) ≤ β := by
    rw [← Finset.sum_attach, Finset.mul_sum]
    change (∑ e : E, α * max (w (l e)) (w (r e))) ≤ β
    exact (Finset.sum_le_sum fun e _ => (hX e).2.2.2).trans hGlobal
  exact ⟨covered m, covered_weight_le m hm w α β hα hBudget, hHits⟩

end Papers.LowTotalDegree.BCSHalting.ALTActualMatchingDeletion
