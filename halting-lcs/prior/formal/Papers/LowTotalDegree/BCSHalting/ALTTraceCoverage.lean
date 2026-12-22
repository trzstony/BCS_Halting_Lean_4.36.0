module

public import Papers.LowTotalDegree.BCSHalting.ALTSpectralCutOrder
public import Papers.LowTotalDegree.BCSHalting.ALTHermitianLipschitz
public import Papers.LowTotalDegree.BCSHalting.AbstentionOverlap
import Mathlib.Tactic

/-! Trace control of the coverage defect for a positive family. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTTraceCoverage

open Matrix ALTHermitianCoarea BaseSchmidtMismatch ALTSpectralCutOrder
open scoped MatrixOrder ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

def traceR (A : Mat) : ℝ := A.trace.re

theorem traceR_basis (u : unitary Mat) (A : Mat) : traceR (basis u A) = traceR A := by
  exact congrArg Complex.re (ALTMatrixSmoothing.conjMap_trace u A)

theorem traceR_weight (v : n → ℝ) : traceR (weight v) = ∑ i, v i := by
  simp [traceR, weight, Matrix.trace_diagonal, Complex.re_sum]

theorem traceR_effect_upper (A P : Mat) (hA : A.PosSemidef) (hP : P ≤ 1) :
    traceR (P * A) ≤ traceR A := by
  have h := Comparison.re_trace_mul_nonneg (Matrix.le_iff.mp hP) hA
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h
  exact sub_nonneg.mp h

omit [DecidableEq n] in
theorem traceR_left_mono (P A B : Mat) (hP : P.PosSemidef) (h : A ≤ B) :
    traceR (P * A) ≤ traceR (P * B) := by
  have hn := Comparison.re_trace_mul_nonneg hP (Matrix.le_iff.mp h)
  simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hn
  exact sub_nonneg.mp hn

theorem traceR_product_diagonal (u : unitary Mat) (v w : n → ℝ) :
    traceR (basis u (weight v) * basis u (weight w)) = ∑ i, v i * w i := by
  rw [← map_mul, traceR_basis]
  have h : weight v * weight w = weight (fun i => v i * w i) := by
    simp only [weight, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]
  rw [h, traceR_weight]

theorem basis_weight_order (u : unitary Mat) (v w : n → ℝ) (h : ∀ i, v i ≤ w i) :
    basis u (weight v) ≤ basis u (weight w) := by
  apply Matrix.le_iff.mpr
  rw [← map_sub, weight_sub]
  exact ALTMatrixSmoothing.conjMap_pos u _ (weight_pos _ (fun i => sub_nonneg.mpr (h i)))

theorem basis_weight_pos (u : unitary Mat) (v : n → ℝ) (h : ∀ i, 0 ≤ v i) :
    (basis u (weight v)).PosSemidef :=
  ALTMatrixSmoothing.conjMap_pos u _ (weight_pos _ h)

omit [Fintype n] in
theorem weight_one : weight (fun _ : n => (1 : ℝ)) = 1 := by
  simp [weight]

theorem basis_weight_le_one (u : unitary Mat) (v : n → ℝ) (h : ∀ i, v i ≤ 1) :
    basis u (weight v) ≤ 1 := by
  simpa only [weight_one, map_one] using basis_weight_order u v (fun _ => 1) h

def positiveTrace {C : Mat} (hC : C.IsHermitian) : ℝ :=
  ∑ i, max (hC.eigenvalues i) 0

def deficit {C : Mat} (hC : C.PosSemidef) : ℝ :=
  ∑ i, (max (1 - √(hC.isHermitian.eigenvalues i)) 0) ^ 2

/-- Scalar spectral loss is controlled by the linear loss at the same eigenvalue. -/
theorem scalar_deficit_le (x : ℝ) (hx : 0 ≤ x) :
    (max (1 - √x) 0) ^ 2 ≤ max (1 - x) 0 := by
  by_cases h1 : x ≤ 1
  · have hs1 : √x ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
    rw [max_eq_left (sub_nonneg.mpr hs1), max_eq_left (sub_nonneg.mpr h1)]
    nlinarith [Real.sq_sqrt hx, mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr hs1)]
  · have hs1 : 1 ≤ √x := Real.one_le_sqrt.mpr (le_of_not_ge h1)
    rw [max_eq_right (sub_nonpos.mpr hs1), max_eq_right (sub_nonpos.mpr (le_of_not_ge h1))]
    norm_num

theorem deficit_le_majorant (C B : Mat) (hC : C.PosSemidef) (hB : B.PosSemidef)
    (h : 1 - C ≤ B) : deficit hC ≤ traceR B := by
  let U := hC.isHermitian.eigenvectorUnitary
  let v := hC.isHermitian.eigenvalues
  let w (i : n) : ℝ := if v i ≤ 1 then 1 else 0
  let P := basis U (weight w)
  have hP : P.PosSemidef := basis_weight_pos U w (fun i => by dsimp [w]; split <;> norm_num)
  have hP' : P ≤ 1 := basis_weight_le_one U w (fun i => by dsimp [w]; split <;> norm_num)
  have hD : 1 - C = basis U (weight (fun i => (1 : ℝ) - v i)) := by
    have hE : C = basis U (weight v) := hC.isHermitian.spectral_theorem
    have hW : weight (fun _ : n => (1 : ℝ)) - weight v = weight (fun i => (1 : ℝ) - v i) :=
      weight_sub _ _
    rw [← hW, map_sub, weight_one, map_one, ← hE]
  calc
    deficit hC ≤ ∑ i, max (1 - v i) 0 :=
      Finset.sum_le_sum fun i _ => scalar_deficit_le _ (hC.eigenvalues_nonneg i)
    _ = traceR (P * (1 - C)) := by
      rw [hD, traceR_product_diagonal]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : v i ≤ 1
      · simp only [w, ite_eq_left hi, one_mul, max_eq_left (sub_nonneg.mpr hi)]
      · simp only [w, ite_eq_right hi, zero_mul, max_eq_right (sub_nonpos.mpr (le_of_not_ge hi))]
    _ ≤ traceR (P * B) := traceR_left_mono _ _ _ hP h
    _ ≤ traceR B := traceR_effect_upper _ _ hB hP'

end Papers.LowTotalDegree.BCSHalting.ALTTraceCoverage
