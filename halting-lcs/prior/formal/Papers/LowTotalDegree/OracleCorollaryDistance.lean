module

public import Papers.LowTotalDegree.OracleCorollaryReplacement
import Mathlib.Tactic

/-! Opposite-side square-root measurement distance on the original mixed
state. This is the amplitude form of the manuscript's two distance uses,
without the otherwise equivalent temporary Naimark dilation. -/

@[expose] public section
namespace Papers.LowTotalDegree.OracleCorollary

open Matrix Finset Cslib.Quantum RevisedTensor
open scoped ComplexOrder MatrixOrder Kronecker

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] [DecidableEq I] [DecidableEq J]

local notation "D" => Matrix (I × J) (I × J) ℂ

omit [DecidableEq I] [DecidableEq J] in
theorem born_sum_right {L : Type} (s : Finset L) (ρ : D)
    (U : Matrix I I ℂ) (F : L → Matrix J J ℂ) :
    born ρ U (∑ l ∈ s, F l) = ∑ l ∈ s, born ρ U (F l) := by
  have he : U ⊗ₖ (∑ l ∈ s, F l) = ∑ l ∈ s, U ⊗ₖ F l := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.mul_sum]
  simp only [born, he, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

/-- Opposite-side agreement is the complement of disagreement on the same
density operator. Trace normalization is not needed. -/
theorem prob_neq_eq (ρ : D) (P : POVM A I) (Q : POVM A J) :
    MixedBlock.prob ρ P Q (fun a b => a ≠ b) =
      ρ.trace.re - ∑ a, born ρ (P.effect a) (Q.effect a) := by
  classical
  unfold MixedBlock.prob
  have he (a : A) : (∑ b, if a ≠ b then born ρ (P.effect a) (Q.effect b) else 0) =
      born ρ (P.effect a) 1 - born ρ (P.effect a) (Q.effect a) := by
    have hdiag := sum_erase_add univ (fun b => born ρ (P.effect a) (Q.effect b)) (mem_univ a)
    rw [← born_sum_right univ, Q.sum_effect] at hdiag
    rw [← hdiag, add_sub_cancel_right, ← show univ.filter (a ≠ ·) = univ.erase a by
      ext b
      simp [ne_comm], sum_filter]
  calc
    _ = ∑ a, ∑ b, if a ≠ b then born ρ (P.effect a) (Q.effect b) else 0 := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases h : a ≠ b <;> simp [h, born]
    _ = _ := by
      simp only [he, sum_sub_distrib, ← born_sum_left univ, P.sum_effect]
      simp only [born, Matrix.one_kronecker_one, one_mul]

private theorem one_action_trace {ρ : D} (hρ : ρ.PosSemidef)
    (U : Matrix I I ℂ) (V : Matrix J J ℂ) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    actionEnergy ρ (CFC.sqrt U ⊗ₖ (1 : Matrix J J ℂ) -
      ((1 : Matrix I I ℂ) ⊗ₖ CFC.sqrt V)) =
    born ρ U 1 + born ρ 1 V - 2 * born ρ (CFC.sqrt U) (CFC.sqrt V) := by
  let S := CFC.sqrt ρ
  let L := CFC.sqrt U ⊗ₖ (1 : Matrix J J ℂ)
  let R := (1 : Matrix I I ℂ) ⊗ₖ CFC.sqrt V
  have hL : Lᴴ = L := by
    simp only [L, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (CFC.sqrt_nonneg U).posSemidef.isHermitian.eq]
  have hR : Rᴴ = R := by
    simp only [R, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (CFC.sqrt_nonneg V).posSemidef.isHermitian.eq]
  have hS : Sᴴ = S := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq
  have hS₂ : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hleft : actionEnergy ρ L = born ρ U 1 := by
    rw [actionEnergy_trace hρ, hL, born]
    unfold L
    rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self _ hU, one_mul]
  have hright : actionEnergy ρ R = born ρ 1 V := by
    rw [actionEnergy_trace hρ, hR, born]
    unfold R
    rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self _ hV, one_mul]
  have hcross : (((L * S)ᴴ) * (R * S)).trace.re = born ρ (CFC.sqrt U) (CFC.sqrt V) := by
    rw [Matrix.conjTranspose_mul, hS, hL]
    have hex : S * L * (R * S) = S * ((L * R) * S) := by simp only [mul_assoc]
    rw [hex, Matrix.trace_mul_comm S, Matrix.mul_assoc (L * R) S S, hS₂, born]
    unfold L R
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  change rectSquare ((L - R) * S) = _
  rw [Matrix.sub_mul, BCSHalting.fresh_rectSquare_sub, hcross]
  change actionEnergy ρ L + actionEnergy ρ R - _ = _
  rw [hleft, hright]

/-- The squared amplitude distance between opposite-side measurements is
at most twice their disagreement. Replacing effects by positive square roots
only increases the positive cross term. -/
theorem opposite_sqrt_distance {ρ : D} (hρ : ρ.PosSemidef) (P : POVM A I) (Q : POVM A J) :
    (∑ a, actionEnergy ρ (CFC.sqrt (P.effect a) ⊗ₖ (1 : Matrix J J ℂ) -
      ((1 : Matrix I I ℂ) ⊗ₖ CFC.sqrt (Q.effect a)))) ≤
      2 * MixedBlock.prob ρ P Q (fun a b => a ≠ b) := by
  have hrootP (a : A) : P.effect a ≤ CFC.sqrt (P.effect a) :=
    sub_nonneg.mp (sqrt_effect_dominates (P.posSemidef a)
      (sub_nonneg.mpr (povm_effect_le_one P a)).posSemidef).nonneg
  have hrootQ (a : A) : Q.effect a ≤ CFC.sqrt (Q.effect a) :=
    sub_nonneg.mp (sqrt_effect_dominates (Q.posSemidef a)
      (sub_nonneg.mpr (povm_effect_le_one Q a)).posSemidef).nonneg
  have hone : born ρ (1 : Matrix I I ℂ) (1 : Matrix J J ℂ) = ρ.trace.re := by
    simp only [born, Matrix.one_kronecker_one, one_mul]
  calc
    _ ≤ ∑ a, (born ρ (P.effect a) 1 + born ρ 1 (Q.effect a) -
        2 * born ρ (P.effect a) (Q.effect a)) := by
      refine sum_le_sum fun a _ => ?_
      rw [one_action_trace hρ _ _ (P.posSemidef a).nonneg (Q.posSemidef a).nonneg]
      have H := born_mono hρ (P.posSemidef a).nonneg (Q.posSemidef a).nonneg (hrootP a) (hrootQ a)
      linarith
    _ = _ := by
      rw [prob_neq_eq]
      simp only [sum_sub_distrib, sum_add_distrib, ← born_sum_left univ, ← born_sum_right univ,
        P.sum_effect, Q.sum_effect, hone, ← mul_sum]
      ring


end Papers.LowTotalDegree.OracleCorollary
