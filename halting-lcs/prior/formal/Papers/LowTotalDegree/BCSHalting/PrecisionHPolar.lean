module

public import Papers.LowTotalDegree.BCSHalting.PrecisionHLocal
import Mathlib.Tactic

/-! The selected H generator polar factors have vanishing rank-normalized
replacement error if the corresponding weighted raw generator cost is
included in the component selection. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHPolar

open Matrix Finset MatrixMachineWitness MatrixGroupGeneration
open PrecisionHLocal PrecisionFiniteCompiler PrecisionColumnLocal
open CornerLocalConjugation CornerWordTransport PolarCornerBothSides
open UniformWordMatrix CornerWordLocalEnvelope SlofstraSixRows
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {m Y : Type} [Fintype m] [DecidableEq m] [Fintype Y]
local notation "M" => Matrix m m ℂ

def polarCost {n : ℕ} (U : Letter (n + 1) → unitary M) (Q : M) : ℝ :=
  ∑ j, locNorm Q (measuredH U j : M) Q ^ 2

theorem polarCost_nonneg {n : ℕ} (U : Letter (n + 1) → unitary M) (Q : M) :
    0 ≤ polarCost U Q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weighted_polarCost [Nonempty m] {n : ℕ} (U : Letter (n + 1) → unitary M)
    (q : Y → M) (ht : ∀ y, 0 < (q y).trace.re) :
    (∑ y, mass (q y) * polarCost U (q y)) =
      ∑ y, ∑ j, ‖derivative (measuredH U j : M) (q y)‖ ^ 2 := by
  unfold polarCost
  simp only [Finset.mul_sum, mass_locNorm_sq (ht _)]

theorem exists_h_polars {n : ℕ} (U : Letter (n + 1) → unitary M)
    (Q : M) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    ∃ V : Fin (hGenerators (n + 1)).length → CornerUnitary Q, ∀ j,
      ‖(measuredH U j : M) * Q - (V j).val‖ / Real.sqrt Q.trace.re ≤
        Real.sqrt (polarCost U Q) := by
  choose V hV _ using fun j => exists_both_errors (measuredH U j) Q hQ hQQ
  refine ⟨V, fun j => ?_⟩
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hV j)
  have ht : ‖(measuredH U j : M) * Q - (V j).val‖ / Real.sqrt Q.trace.re ≤
      locNorm Q (measuredH U j : M) Q :=
    div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _)
  refine ht.trans (Real.le_sqrt_of_sq_le ?_)
  exact Finset.single_le_sum (fun t _ => sq_nonneg (locNorm Q (measuredH U t : M) Q))
    (Finset.mem_univ j)

omit [Fintype Y] in
/-- The exact main coefficient is unchanged when converting the weighted
raw estimate to the trace normalized by the rank of the selected block. -/
theorem raw_local_norm [Nonempty m] {n : ℕ} (U : Letter (n + 1) → unitary M)
    {Q : M} (hQ : 0 < Q.trace.re) (X : Test Q) (C ρ : ℝ)
    (g : HaltingGroupWitness.Word (PLetter (n + 1))) (j : HLetter (n + 1))
    (hr : localErr U C g j X.val ≤ mass Q * ρ) :
    locNorm Q (measuredTarget U g j).val X.val ^ 2 ≤
      C * (∑ t, locNorm Q (measuredH U t).val X.val ^ 2) + ρ := by
  apply (mul_le_mul_iff_right₀ (by exact div_pos hQ (by positivity) : 0 < mass Q)).mp
  rw [mass_locNorm_sq hQ, mul_add, mul_left_comm _ C, Finset.mul_sum]
  simp only [mass_locNorm_sq hQ]
  exact (sub_le_iff_le_add.mp hr).trans_eq (add_comm _ _)

omit [Fintype Y] in
/-- Three-factor polar telescoping costs twice each supported-factor error;
the outer unitary occurs twice and the inner one occurs once. -/
theorem conjugate_polar_error (Q : M) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (X : Test Q) (U W : unitary M) (u w : CornerUnitary Q) (ε δ : ℝ)
    (hu : ‖(U : M) * Q - u.val‖ / Real.sqrt Q.trace.re ≤ ε)
    (hw : ‖(W : M) * Q - w.val‖ / Real.sqrt Q.trace.re ≤ δ) :
    |locNorm Q ((U : M) * (W : M) * (U : M)ᴴ) X.val -
      locNorm Q (u.val * w.val * u.valᴴ) X.val| ≤ 4 * ε + 2 * δ := by
  let a : Fin 3 → unitary M := ![U, W, star U]
  let v : Fin 3 → CornerUnitary Q := ![u, w, adjointCorner hQ u]
  let L : List (Fin 3) := [0, 1, 2]
  let T : M := (U : M) * (W : M) * (U : M)ᴴ
  let V := product (product u w) (adjointCorner hQ u)
  have hT : ((L.map a).prod : M) = T := by
    change ((U * (W * (star U * 1)) : unitary M) : M) = T
    rw [mul_one]
    exact (Matrix.mul_assoc _ _ _).symm
  have hV : (word hQ hQQ v L).val = V.val := by
    change u.val * (w.val * (u.valᴴ * Q)) = u.val * w.val * u.valᴴ
    rw [show u.valᴴ * Q = u.valᴴ from (adjointCorner hQ u).right, Matrix.mul_assoc]
  have hR := word_right_error hQ hQQ a v L
  have hL := word_left_error hQ hQQ a v L
  rw [hT, hV] at hR hL
  change ‖T * Q - V.val‖ ≤
    ‖(U : M) * Q - u.val‖ + (‖(W : M) * Q - w.val‖ + (‖(U : M)ᴴ * Q - u.valᴴ‖ + 0)) at hR
  change ‖Q * T - V.val‖ ≤
    ‖Q * (U : M) - u.val‖ + (‖Q * (W : M) - w.val‖ + (‖Q * (U : M)ᴴ - u.valᴴ‖ + 0)) at hL
  have hUL := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (left_right_polar_errors_eq U Q u.val hQ u.left u.right)
  have hWL := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (left_right_polar_errors_eq W Q w.val hQ w.left w.right)
  have hstarL : ‖(U : M)ᴴ * Q - u.valᴴ‖ = ‖Q * (U : M) - u.val‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose (Q * (U : M) - u.val),
      conjTranspose_sub, conjTranspose_mul, hQ.eq]
  have hstarR : ‖Q * (U : M)ᴴ - u.valᴴ‖ = ‖(U : M) * Q - u.val‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose ((U : M) * Q - u.val),
      conjTranspose_sub, conjTranspose_mul, hQ.eq]
  rw [hstarL, hUL] at hR
  rw [hstarR, hUL, hWL] at hL
  obtain ⟨hX₁, hX₂⟩ := X.ambient hQ hQQ
  have he := commutator_change Q X.val T V.val X.left X.right hX₁ hX₂
  have hnorm : |‖comm T X.val‖ - ‖comm V.val X.val‖| ≤
      4 * ‖(U : M) * Q - u.val‖ + 2 * ‖(W : M) * Q - w.val‖ :=
    (abs_norm_sub_norm_le _ _).trans (by linarith only [he, hR, hL])
  change |locNorm Q T X.val - locNorm Q V.val X.val| ≤ _
  unfold locNorm
  rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_div_of_nonneg_right hnorm (Real.sqrt_nonneg _)).trans
  rw [add_div, mul_div_assoc, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num))
    (mul_le_mul_of_nonneg_left hw (by norm_num))

end Papers.LowTotalDegree.BCSHalting.PrecisionHPolar
