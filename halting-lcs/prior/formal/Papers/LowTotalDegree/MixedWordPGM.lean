module

public import Papers.LowTotalDegree.RectangularRounding
import Mathlib.Tactic

/-!
# A single word predictor for a mixed state

The ensemble is formed by summing the original left-space positive effects over a finite
coefficient family. One PGM then gives the average bound, without conditioning the measurement
on which coefficient was used.
-/

@[expose] public section

namespace Papers.LowTotalDegree.MixedWordPGM

open Matrix Finset Comparison PGM
open _root_.Papers.LowTotalDegree.Filter
open scoped MatrixOrder ComplexOrder

variable {a b e L J Z S : Type} [Fintype a] [Fintype b] [Fintype e] [Fintype L]
variable [DecidableEq a] [DecidableEq b] [Fintype J] [Fintype S] [DecidableEq S]

/-- The disagreement for a finite family of rectangular coefficient matrices. -/
noncomputable def familyLoss {D : Type} [Fintype D] (X : e → Matrix a b ℂ)
    (P : D → Matrix a a ℂ) (Q : D → Matrix b b ℂ) : ℝ :=
  ∑ i, RectangularRounding.loss (X i) P Q

/-- Evaluation error of one word predictor on the entire family. -/
noncomputable def familyEvalLoss (w : J → ℝ) (z : J → Z) (A : J → S → Matrix a a ℂ)
    (ev : L → Z → S) (X : e → Matrix a b ℂ) (Q : L → Matrix b b ℂ) : ℝ :=
  ∑ i, RectangularRounding.evalLoss w z A ev (X i) Q

omit [DecidableEq a] [DecidableEq b] in
/-- Move the sum over the coefficient family outside the average over query pairs. -/
theorem familyEvalLoss_eq (w : J → ℝ) (z : J → Z) (A : J → S → Matrix a a ℂ) (ev : L → Z → S)
    (X : e → Matrix a b ℂ) (Q : L → Matrix b b ℂ) :
    familyEvalLoss w z A ev X Q = ∑ j, w j * familyLoss X (A j) (grp ev Q (z j)) := by
  simp only [familyEvalLoss, RectangularRounding.evalLoss, familyLoss, Finset.mul_sum]
  exact Finset.sum_comm

/-- The left-space ensemble induced by a right word measurement. -/
def ensemble (X : e → Matrix a b ℂ) (Q : L → Matrix b b ℂ) (P : L) : Matrix a a ℂ :=
  ∑ i, X i * Q P * (X i)ᴴ

/-- The mass of the family is the total squared norm of its coefficient matrices. -/
noncomputable def familyMass (X : e → Matrix a b ℂ) : ℝ :=
  ∑ i, (((X i)ᴴ * X i).trace).re

omit [Fintype a] [DecidableEq a] in
private theorem ensemble_pos (X : e → Matrix a b ℂ) {Q : L → Matrix b b ℂ}
    (hQ : IsPOVM Q) (P : L) : (ensemble X Q P).PosSemidef :=
  posSemidef_sum _ fun i _ => (hQ.1 P).mul_mul_conjTranspose_same (X i)

omit [DecidableEq a] in
/-- The ensemble mass is independent of the choice of complete measurement. -/
theorem ensemble_mass (X : e → Matrix a b ℂ) {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) :
    (∑ P, ensemble X Q P).trace.re = familyMass X := by
  rw [show (∑ P, ensemble X Q P) = ∑ i, X i * (X i)ᴴ by
    unfold ensemble
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hQ.2, Matrix.mul_one]]
  simp only [trace_sum, Complex.re_sum, familyMass, trace_mul_comm (X _) ((X _)ᴴ)]

omit [DecidableEq a] [DecidableEq b] in
/-- The disagreement for the family is the mass minus the success against its ensemble. -/
theorem familyLoss_eq (X : e → Matrix a b ℂ)
    (P : L → Matrix a a ℂ) (Q : L → Matrix b b ℂ) :
    familyLoss X P Q = familyMass X - ∑ k, (P k * ensemble X Q k).trace.re := by
  simp only [familyLoss, RectangularRounding.loss, Finset.sum_sub_distrib, familyMass]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [ensemble, Matrix.mul_sum, trace_sum, Complex.re_sum, Matrix.mul_assoc]

omit [Fintype a] [DecidableEq a] [DecidableEq b] [Fintype S] in
private theorem ensemble_group (X : e → Matrix a b ℂ) (Q : L → Matrix b b ℂ)
    (ev : L → Z → S) (z : Z) (a : S) :
    ∑ k ∈ univ.filter (fun k => ev k z = a), ensemble X Q k =
      ensemble X (grp ev Q z) a := by
  simp only [ensemble, grp]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]

/-- A single left-space PGM obtains at most four times the mixed-state evaluation error.
The bound is for the sum of all components and does not assume normalization. -/
theorem pgm_word_family [Nonempty L] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (z : J → Z)
    {A : J → S → Matrix a a ℂ} (hA : ∀ j, IsPOVM (A j)) (ev : L → Z → S)
    (X : e → Matrix a b ℂ) {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q)
    (hsep : ∀ a b, a ≠ b → (1 : ℝ) / 2 ≤
      ∑ j, w j * (if ev a (z j) = ev b (z j) then 0 else 1)) :
    ∃ P : L → Matrix a a ℂ, IsPOVM P ∧ familyLoss X P Q ≤ 4 * familyEvalLoss w z A ev X Q := by
  classical
  let P₀ : L := Classical.choice inferInstance
  let c : L → ℝ := fun P => if P = P₀ then 1 else 0
  have hc : ∀ P, 0 ≤ c P := fun P => by
    unfold c
    split <;> norm_num
  have hc1 : ∑ P, c P = 1 := by simp [c]
  have hpos : ∀ i, (ensemble X Q i).PosSemidef := ensemble_pos X hQ
  have h := (pgm_lemma hpos hc hc1 w hw (fun j P => ev P (z j)) A hA).2
    (1 / 2) (by norm_num) hsep
  simp only [ensemble_mass X hQ, ensemble_group, ← familyLoss_eq] at h
  rw [← familyEvalLoss_eq] at h
  exact ⟨pgm (ensemble X Q) c, pgm_isPOVM hpos hc hc1, by linarith⟩

end Papers.LowTotalDegree.MixedWordPGM
