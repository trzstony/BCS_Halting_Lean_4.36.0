module

public import Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
public import Papers.LowTotalDegree.BCSHalting.HaltingConjugacyWords
import Mathlib.Tactic

/-! Step 4 weighted row and commutator relator estimates. Telescoping
works before tracial rounding: each expression retains the fixed Schmidt
weight on its right, and the left/right estimates use only unitarity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseWeightedRelators

open Matrix SlofstraSixRows HaltingConjugacyWords BaseRestrictionGap
open scoped Matrix.Norms.Frobenius

variable {I n : Type} [Fintype n] [DecidableEq n]

/-- Move the letters across a fixed inter-leg matrix from right to left. -/
theorem weighted_telescoping_on (X Y : I → U n) (D : Matrix n n ℂ) (u : ℝ)
    (w : List I)
    (hu : ∀ i ∈ w, ‖(X i : Matrix n n ℂ) * D - D * (Y i : Matrix n n ℂ)‖ ≤ u) :
    ‖((eval X w : U n) : Matrix n n ℂ) * D -
      D * ((eval Y w : U n) : Matrix n n ℂ)‖ ≤ w.length * u := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hh : (X i : Matrix n n ℂ) * ((eval X w : U n) : Matrix n n ℂ) * D -
        D * ((Y i : Matrix n n ℂ) * ((eval Y w : U n) : Matrix n n ℂ)) =
      (X i : Matrix n n ℂ) * (((eval X w : U n) : Matrix n n ℂ) * D -
        D * ((eval Y w : U n) : Matrix n n ℂ)) +
        ((X i : Matrix n n ℂ) * D - D * (Y i : Matrix n n ℂ)) *
          ((eval Y w : U n) : Matrix n n ℂ) := by
      noncomm_ring
    rw [eval_cons, eval_cons, Submonoid.coe_mul, Submonoid.coe_mul, hh]
    apply (norm_add_le _ _).trans
    rw [frobenius_unitary_mul, frobenius_mul_unitary, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    exact add_le_add (ih (fun j hj => hu j (List.mem_cons_of_mem _ hj)))
      (hu i List.mem_cons_self)

theorem weighted_telescoping (X Y : I → U n) (D : Matrix n n ℂ) (u : ℝ)
    (hu : ∀ i, ‖(X i : Matrix n n ℂ) * D - D * (Y i : Matrix n n ℂ)‖ ≤ u)
    (w : List I) :
    ‖((eval X w : U n) : Matrix n n ℂ) * D -
      D * ((eval Y w : U n) : Matrix n n ℂ)‖ ≤ w.length * u :=
  weighted_telescoping_on X Y D u w (fun j _ => hu j)

def signedUnitary (n : Type) [Fintype n] [DecidableEq n] (b : Bool) : U n :=
  if b then -1 else 1

theorem signedUnitary_mul_self (b : Bool) : signedUnitary n b * signedUnitary n b = 1 := by
  cases b <;> simp [signedUnitary]

/-- Multiplying the row word by its central sign gives a relator measuring
distance from the identity, with no extra factor. -/
theorem row_word_defect_on (X Y : I → U n) (D : Matrix n n ℂ) (u : ℝ)
    (w : List I)
    (hu : ∀ i ∈ w, ‖(X i : Matrix n n ℂ) * D - D * (Y i : Matrix n n ℂ)‖ ≤ u)
    (b : Bool) (hY : eval Y w = signedUnitary n b) :
    ‖(((eval X w * signedUnitary n b : U n) : Matrix n n ℂ) - 1) * D‖ ≤ w.length * u := by
  have h := weighted_telescoping_on X Y D u w hu
  rw [hY] at h
  cases b
  · simpa [signedUnitary, Matrix.sub_mul] using h
  · have hneg : (((eval X w * signedUnitary n true : U n) : Matrix n n ℂ) - 1) * D =
        -(((eval X w : U n) : Matrix n n ℂ) * D - D * (signedUnitary n true : Matrix n n ℂ)) := by
      simp only [signedUnitary, ↓reduceIte, Submonoid.coe_mul, Unitary.coe_neg, Submonoid.coe_one,
        mul_neg, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, neg_mul]
      abel
    rwa [hneg, norm_neg]

theorem row_word_defect (X Y : I → U n) (D : Matrix n n ℂ) (u : ℝ)
    (hu : ∀ i, ‖(X i : Matrix n n ℂ) * D - D * (Y i : Matrix n n ℂ)‖ ≤ u)
    (w : List I) (b : Bool) (hY : eval Y w = signedUnitary n b) :
    ‖(((eval X w * signedUnitary n b : U n) : Matrix n n ℂ) - 1) * D‖ ≤ w.length * u :=
  row_word_defect_on X Y D u w (fun j _ => hu j) b hY

/-- The commutator of any two same-row involutions is a length-four
relator, so it has the corresponding bound with coefficient four. -/
theorem commutator_word_defect_on (X Y : I → U n) (D : Matrix n n ℂ) (u : ℝ)
    (i j : I)
    (hui : ‖(X i : Matrix n n ℂ) * D - D * (Y i : Matrix n n ℂ)‖ ≤ u)
    (huj : ‖(X j : Matrix n n ℂ) * D - D * (Y j : Matrix n n ℂ)‖ ≤ u)
    (hx : ∀ k, X k * X k = 1) (hy : ∀ k, Y k * Y k = 1)
    (hComm : Commute (Y i) (Y j)) :
    ‖(((X i * X j * (X i)⁻¹ * (X j)⁻¹ : U n) : Matrix n n ℂ) - 1) * D‖ ≤ 4 * u := by
  have hY : eval Y [i,j,i,j] = signedUnitary n false := by
    simp only [signedUnitary, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, mul_one]
    rw [← mul_assoc (Y j), hComm.eq.symm, mul_assoc (Y i), hy j, mul_one, hy i]
  have h := row_word_defect_on X Y D u [i,j,i,j] (by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> assumption) false hY
  simpa only [signedUnitary, Bool.false_eq_true, ↓reduceIte, eval_cons, eval_nil, mul_one,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat,
    inv_eq_of_mul_eq_one_right (hx i), inv_eq_of_mul_eq_one_right (hx j), mul_assoc] using h

theorem commutator_word_defect (X Y : I → U n) (D : Matrix n n ℂ) (u : ℝ)
    (hu : ∀ i, ‖(X i : Matrix n n ℂ) * D - D * (Y i : Matrix n n ℂ)‖ ≤ u)
    (i j : I) (hx : ∀ k, X k * X k = 1) (hy : ∀ k, Y k * Y k = 1)
    (hComm : Commute (Y i) (Y j)) :
    ‖(((X i * X j * (X i)⁻¹ * (X j)⁻¹ : U n) : Matrix n n ℂ) - 1) * D‖ ≤ 4 * u :=
  commutator_word_defect_on X Y D u i j (hu i) (hu j) hx hy hComm

end Papers.LowTotalDegree.BCSHalting.BaseWeightedRelators
