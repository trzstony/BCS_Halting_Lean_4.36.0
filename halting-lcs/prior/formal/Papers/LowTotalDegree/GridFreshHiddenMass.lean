module

public import Papers.LowTotalDegree.GridJointFineNorm
public import Papers.LowTotalDegree.GridOrderedJoint
public import Papers.LowTotalDegree.GridFreshReplacement
import Mathlib.Tactic

/-! Hidden-slot averaging of the actual ideal fresh-filter norm. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped BigOperators MatrixOrder ComplexOrder

variable {N Q H A I : Type} [Fintype N] [Fintype Q] [Fintype H] [Fintype A] [Fintype I]

open scoped Classical in
/-- The average of the two ideal oriented squared norms is exactly the
hidden-slot error mass minus the mass with errors in both slots. -/
theorem grid_hidden_fresh_mass_eq
    (p : Q → ℝ) (V : Q × Q → Matrix H N ℂ) (x z : Q × Q → H → A)
    (table : I → Q → A) (D : I → Matrix N Unit ℂ) (u : I → N → ℂ) (w : I → ℝ)
    (hw : ∀ i, D i * (D i)ᴴ = (w i : ℂ) • vecMulVec (u i) (star (u i))) :
    let μ (q : Q × Q) (i : I) j := Complex.normSq ((V q *ᵥ u i) j)
    let E q a := symbolProjector (x q) a
    let F q a := symbolProjector (z q) a
    let Lx := gridFreshLoss p table (fun t i a => E t a *
      (F t (table i t.2) * V t * D i))
    let Lz := gridFreshLoss p table (fun t i a => F t.swap a *
      (E t.swap (table i t.2) * V t.swap * D i))
    let q (t : HiddenPair Q × I) :=
      fineError (μ t.1.2 t.2) (hiddenLabel x z t.1) (table t.2 (hiddenTested t.1))
    let sp := ∑ t, hiddenColumnWeight p w t * q t
    let J := ∑ t : HiddenPair Q × I, hiddenColumnWeight p w t * ∑ j, if
      x t.1.2 j ≠ table t.2 t.1.2.1 ∧ z t.1.2 j ≠ table t.2 t.1.2.2 then μ t.1.2 t.2 j else 0
    (Lx + Lz) / 2 = sp - J := by
  let μ (q : Q × Q) (i : I) j := Complex.normSq ((V q *ᵥ u i) j)
  let E q a := symbolProjector (x q) a
  let F q a := symbolProjector (z q) a
  let Ax (t : Q × Q) i := ∑ j, if z t j = table i t.2 ∧ x t j ≠ table i t.1 then μ t i j else 0
  let Az (t : Q × Q) i := ∑ j, if x t j = table i t.1 ∧ z t j ≠ table i t.2 then μ t i j else 0
  have hx (t : Q × Q) (i : I) :=
    grid_joint_fine_norm (V t) (D i) (u i) (w i) (hw i) (x t) (z t) (table i t.1) (table i t.2)
  have hz (t : Q × Q) (i : I) :=
    grid_joint_fine_norm (V t.swap) (D i) (u i) (w i) (hw i) (z t.swap) (x t.swap)
      (table i t.1) (table i t.2)
  have hx' (t : Q × Q) (i : I) :
      (∑ a, if a ≠ table i t.1 then rectSquare (E t a * (F t (table i t.2) * V t * D i)) else 0) =
        w i * Ax t i := hx t i
  have hz' (t : Q × Q) (i : I) :
      (∑ a, if a ≠ table i t.1 then
        rectSquare (F t.swap a * (E t.swap (table i t.2) * V t.swap * D i)) else 0) =
        w i * Az t.swap i := hz t i
  have hswap :
      (∑ t : Q × Q, (p t.1 * p t.2) * ∑ i, w i * Az t.swap i) =
        ∑ t : Q × Q, (p t.1 * p t.2) * ∑ i, w i * Az t i := by
    simp only [Fintype.sum_prod_type, Prod.swap_prod_mk]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by rw [mul_comm (p r) (p q)]
  dsimp only
  change (gridFreshLoss p table (fun t i a => E t a * (F t (table i t.2) * V t * D i)) +
    gridFreshLoss p table
      (fun t i a => F t.swap a * (E t.swap (table i t.2) * V t.swap * D i))) / 2 = _
  simp only [gridFreshLoss, hx', hz', hswap]
  rw [← sum_sub_distrib]
  have he (t : HiddenPair Q × I) :
      hiddenColumnWeight p w t * fineError (μ t.1.2 t.2) (hiddenLabel x z t.1)
          (table t.2 (hiddenTested t.1)) -
        hiddenColumnWeight p w t * (∑ j, if x t.1.2 j ≠ table t.2 t.1.2.1 ∧
          z t.1.2 j ≠ table t.2 t.1.2.2 then μ t.1.2 t.2 j else 0) =
      hiddenColumnWeight p w t * (if t.1.1 then Az t.1.2 t.2 else Ax t.1.2 t.2) := by
    rw [← mul_sub]
    obtain ⟨⟨b, t⟩, i⟩ := t
    cases b
    · simpa [fineError, hiddenLabel, hiddenTested, Ax, and_comm] using
        congrArg (hiddenColumnWeight p w ((false, t), i) * ·)
          (grid_fine_error_difference (μ t i) (z t) (x t) (table i t.2) (table i t.1))
    · exact congrArg (hiddenColumnWeight p w ((true, t), i) * ·)
          (grid_fine_error_difference (μ t i) (x t) (z t) (table i t.1) (table i t.2))
  trans (∑ t : HiddenPair Q × I,
    hiddenColumnWeight p w t * (if t.1.1 then Az t.1.2 t.2 else Ax t.1.2 t.2))
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, hiddenColumnWeight, Bool.false_eq_true,
      ite_true, ite_false, ← mul_assoc]
    simp only [add_div, sum_div, mul_sum]
    conv_lhs => rw [add_comm]
    congr 1 <;>
      exact sum_congr rfl fun q _ => sum_congr rfl fun z _ => sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun t _ => (he t).symm

end Papers.LowTotalDegree.Grid
