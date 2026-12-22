module

public import Papers.LowTotalDegree.RevisedTensor.SeparateModes
public import Papers.LowTotalDegree.RevisedTensor.PowerTableSDP
import Mathlib.Tactic

/-! Postprocess the partial joint forecast into separate complete labels. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N H Q A : Type*} [Fintype N] [DecidableEq N] [Fintype H] [Fintype Q]
  [Fintype A] [Nonempty A]

omit [Fintype Q] [Fintype A] [Nonempty A] in
theorem indexEquiv_separate {n : ℕ} (g : PowerIndex (Q → A) n) (x : PowerIndex Q n) (i : Fin n) :
    powerIndexEquiv A n (separateEval n g x) i =
      powerIndexEquiv (Q → A) n g i (powerIndexEquiv Q n x i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [indexEquiv_head (A := A) (n := n) (separateEval (n + 1) g x),
        indexEquiv_head (A := Q → A) (n := n) g, indexEquiv_head (A := Q) (n := n) x]
      rfl
    · rw [indexEquiv_tail (A := A) (n := n) (separateEval (n + 1) g x) j,
        indexEquiv_tail (A := Q → A) (n := n) g j, indexEquiv_tail (A := Q) (n := n) x j]
      exact ih g.2 x.2 j

set_option maxHeartbeats 400000 in
-- Unnormalize each conditional distribution and sum the mode comparison over outcomes.
open scoped Classical in
theorem partial_to_separate (n : ℕ)
    (p : PowerIndex Q n → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (Z : Matrix (PowerIndex N n) H ℂ)
    (P : Option (PowerIndex Q n → PowerIndex A n) → Matrix H H ℂ)
    (hP : Comparison.IsPOVM P) :
    ∃ label : Option (PowerIndex Q n → PowerIndex A n) → PowerIndex (Q → A) n,
      2 * (∑ g, rectTableScore p (effectPower M n) Z g (P (some g))) -
        (∑ g, (Zᴴ * Z * P (some g)).trace.re) ≤
      ∑ o, rectTableScore p (effectPower M n) Z (separateEval n (label o)) (P o) := by
  let Ω o := Z * P o * Zᴴ
  have hΩ (o : Option (PowerIndex Q n → PowerIndex A n)) : (Ω o).PosSemidef :=
    (hP.1 o).mul_mul_conjTranspose_same Z
  have hhit (o : Option (PowerIndex Q n → PowerIndex A n)) (x : PowerIndex Q n)
      (a : PowerIndex A n) :
      weightedOutcome M n (Ω o) x a = (Zᴴ * effectPower M n x a * Z * P o).trace.re := by
    unfold weightedOutcome
    simpa only [Ω, Matrix.mul_assoc] using congrArg Complex.re
      (Matrix.trace_mul_comm (effectPower M n x a * Z * P o) Zᴴ)
  have hmass (o : Option (PowerIndex Q n → PowerIndex A n)) :
      (Ω o).trace.re = (Zᴴ * Z * P o).trace.re := by
    simpa only [Ω, Matrix.mul_assoc] using congrArg Complex.re (Matrix.trace_mul_comm (Z * P o) Zᴴ)
  have he (g : PowerIndex Q n → PowerIndex A n) :
      ∃ k : PowerIndex (Q → A) n, 2 * rectTableScore p (effectPower M n) Z g (P (some g)) -
        (Zᴴ * Z * P (some g)).trace.re ≤
        rectTableScore p (effectPower M n) Z (separateEval n k) (P (some g)) := by
    obtain ⟨b, hb⟩ := separate_modes_for_state M hM n (Ω (some g)) (hΩ (some g))
    let k := (powerIndexEquiv (Q → A) n).symm b
    refine ⟨k, ?_⟩
    have hk :
        separateEval n k =
          fun y => (powerIndexEquiv A n).symm (fun i => b i (powerIndexEquiv Q n y i)) := by
      funext y
      apply (powerIndexEquiv A n).injective
      funext i
      simp only [indexEquiv_separate, k, Equiv.apply_symm_apply]
    have hlocal (x : PowerIndex Q n) :=
      mul_le_mul_of_nonneg_left (hb x (g x)) (hp x)
    have hs := sum_le_sum fun x (_ : x ∈ univ) => hlocal x
    simp only [← congrFun hk, hhit, hmass, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp1, one_mul, mul_left_comm (p _) (2 : ℝ), ← Finset.mul_sum] at hs
    unfold rectTableScore
    linarith only [hs]
  choose k hk using he
  let fallback : PowerIndex (Q → A) n := Classical.choice inferInstance
  let label (o : Option (PowerIndex Q n → PowerIndex A n)) := o.elim fallback k
  have hnone : 0 ≤ rectTableScore p (effectPower M n) Z (separateEval n fallback) (P none) := by
    unfold rectTableScore
    refine sum_nonneg fun x _ => mul_nonneg (hp x) ?_
    rw [← hhit]
    exact weightedOutcome_nonneg M hM n _ (hΩ none) _ _
  refine ⟨label, ?_⟩
  rw [Fintype.sum_option]
  have hsum := sum_le_sum fun g (_ : g ∈ univ) => hk g
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  change _ ≤ rectTableScore p (effectPower M n) Z (separateEval n fallback) (P none) +
    ∑ g, rectTableScore p (effectPower M n) Z (separateEval n (k g)) (P (some g))
  linarith only [hsum, hnone]

end Papers.LowTotalDegree.RevisedTensor
