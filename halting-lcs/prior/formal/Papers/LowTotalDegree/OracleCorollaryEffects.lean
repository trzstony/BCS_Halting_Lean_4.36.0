module

public import Papers.LowTotalDegree.MixedBlockEvents
public import Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
import Mathlib.Tactic

/-! Group the effects of a transcript preceding the single oracle reply. -/

@[expose] public section
namespace Papers.LowTotalDegree.OracleCorollary

open Matrix Finset Cslib.Quantum StrategyMatrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {I J A T C X : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype T] [Fintype C]
  [DecidableEq I] [DecidableEq J]

/-- The transcript measurement does not depend on the oracle reply. The
reply only selects which of its transcript effects are grouped as rejection. -/
def rejectionEffect (M : POVM T I) (reject : T → A → Bool) (a : A) : Matrix I I ℂ :=
  (mapOutcome (fun t => reject t a) M).effect true

omit [Fintype A] in
theorem rejectionEffect_nonneg (M : POVM T I) (reject : T → A → Bool) (a : A) :
    0 ≤ rejectionEffect M reject a :=
  ((mapOutcome (fun t => reject t a) M).posSemidef true).nonneg

omit [Fintype A] in
/-- A coarse-grained rejection effect is a contraction. -/
theorem povm_effect_le_one {L : Type} [Fintype L] (M : POVM L I) (a : L) :
    M.effect a ≤ 1 := by
  classical
  have h := Finset.sum_erase_add univ M.effect (mem_univ a)
  rw [M.sum_effect, add_comm] at h
  rw [← h]
  exact le_add_of_nonneg_right (sum_nonneg fun l _ => (M.posSemidef l).nonneg)

omit [Fintype A] in
theorem rejectionEffect_le_one (M : POVM T I) (reject : T → A → Bool) (a : A) :
    rejectionEffect M reject a ≤ 1 :=
  povm_effect_le_one (mapOutcome (fun t => reject t a) M) true

/-- Born pairing of two effects in the manuscript's original density matrix. -/
noncomputable def born (ρ : Matrix (I × J) (I × J) ℂ) (U : Matrix I I ℂ)
    (V : Matrix J J ℂ) : ℝ :=
  ((U ⊗ₖ V) * ρ).trace.re

omit [DecidableEq I] [DecidableEq J] in
theorem born_nonneg {ρ : Matrix (I × J) (I × J) ℂ} (hρ : ρ.PosSemidef)
    {U : Matrix I I ℂ} {V : Matrix J J ℂ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    0 ≤ born ρ U V :=
  Comparison.re_trace_mul_nonneg
    ((Matrix.nonneg_iff_posSemidef.mp hU).kronecker (Matrix.nonneg_iff_posSemidef.mp hV)) hρ

omit [DecidableEq I] [DecidableEq J] in
/-- Order-preserving Born pairing, for later use with the grouped effects. -/
theorem born_mono {ρ : Matrix (I × J) (I × J) ℂ} (hρ : ρ.PosSemidef)
    {U U' : Matrix I I ℂ} {V V' : Matrix J J ℂ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hU' : U ≤ U') (hV' : V ≤ V') :
    born ρ U V ≤ born ρ U' V' := by
  have h := sub_nonneg.mpr (BCSHalting.TraceCharacter.kronecker_mono_effect hU hV hU' hV')
  have hp := Comparison.re_trace_mul_nonneg (Matrix.nonneg_iff_posSemidef.mp h) hρ
  simpa only [born, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using hp

omit [DecidableEq I] [DecidableEq J] in
theorem born_sum_left {L : Type} (s : Finset L) (ρ : Matrix (I × J) (I × J) ℂ)
    (F : L → Matrix I I ℂ) (V : Matrix J J ℂ) :
    born ρ (∑ l ∈ s, F l) V = ∑ l ∈ s, born ρ (F l) V := by
  have he : (∑ l ∈ s, F l) ⊗ₖ V = ∑ l ∈ s, F l ⊗ₖ V := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.sum_mul]
  simp only [born, he, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

/-- Grouping the transcript effects gives exactly the rejection probability
on the unchanged density operator, not just a bound. -/
theorem prob_eq_grouped (ρ : Matrix (I × J) (I × J) ℂ)
    (M : POVM T I) (B : POVM A J) (reject : T → A → Bool) :
    MixedBlock.prob ρ M B (fun t a => reject t a = true) =
      ∑ a, born ρ (rejectionEffect M reject a) (B.effect a) := by
  unfold MixedBlock.prob
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [rejectionEffect, mapOutcome_effect, born_sum_left, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : reject t a = true <;> simp [h, born]

/-- Grouped rejection probability for the original one-query protocol. -/
noncomputable def rejection (ρ : Matrix (I × J) (I × J) ℂ)
    (w : C → ℝ) (x : C → X) (R : C → A → Matrix I I ℂ)
    (B : X → A → Matrix J J ℂ) : ℝ :=
  ∑ c, w c * ∑ a, born ρ (R c a) (B (x c) a)

theorem rejection_eq_transcript (ρ : Matrix (I × J) (I × J) ℂ)
    (w : C → ℝ) (x : C → X) (M : C → POVM T I)
    (reject : C → T → A → Bool) (B : X → POVM A J) :
    rejection ρ w x (fun c => rejectionEffect (M c) (reject c))
      (fun ξ => (B ξ).effect) =
      ∑ c, w c * MixedBlock.prob ρ (M c) (B (x c)) (fun t a => reject c t a = true) := by
  simp only [rejection, prob_eq_grouped]


end Papers.LowTotalDegree.OracleCorollary
