module

public import Papers.LowTotalDegree.BCSHalting.ALTCommonCoarea
import Mathlib.Tactic

/-! ALT Lemma 2.3 for actual matrices, using normalized trace and the
averaged energy with factor 1/4. Thresholds are selected through a
finite law on genuine interval spectral cuts. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTNormalizedCoarea

open Matrix ALTMatrixCoarea ALTHermitianCoarea ALTCommonCoarea
open scoped ComplexOrder

variable {J n k : Type} [Fintype J] [Fintype n] [DecidableEq n] [Fintype k]

def denom (n k : Type) [Fintype n] [Fintype k] : ℝ :=
  4 * (Fintype.card k : ℝ) * Fintype.card n

def normalizedEnergy (U : k → unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) : ℝ :=
  energy U X / denom n k

def normalizedTrace (X : Matrix n n ℂ) : ℝ := (Matrix.trace X).re / Fintype.card n

private theorem renormalize (d h a t e : ℝ) (hd : 0 < d) (hh : 0 < h) (ha : 0 < a)
    (ht : 0 ≤ t) :
    √(2 * h * (t / a)) * √e / (4 * h * d) =
      √((t / d) / (2 * a)) * √(e / (4 * h * d)) := by
  let D := 4 * h * d
  have hD : 0 < D := by dsimp [D]; positivity
  have hM : 0 ≤ 2 * h * (t / a) := by positivity
  have hN : 0 ≤ (t / d) / (2 * a) := by positivity
  change √(2*h*(t/a)) * √e / D = _
  calc
    _ = √((2 * h * (t/a) * e) / D^2) := by
      rw [Real.sqrt_div' _ (sq_nonneg D), Real.sqrt_mul hM, Real.sqrt_sq hD.le]
    _ = √(((t / d) / (2 * a)) * (e / (4 * h * d))) := by
      congr 1
      dsimp [D]
      field_simp; ring
    _ = _ := Real.sqrt_mul hN _

/-- Uniform common-threshold bound in ALT's normalization. -/
theorem exists_common_normalized_threshold [Nonempty n] [Nonempty k]
    (U : k → unitary (Matrix n n ℂ)) (X : J → Matrix n n ℂ) (hX : ∀ j, (X j).PosSemidef)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ s, a < s ∧ s ≤ b ∧
      (b-a) * (∑ j, normalizedEnergy U (spectralCut (hX j).isHermitian s)) ≤
        √((∑ j, normalizedTrace (X j)) / (2*a)) *
        √(∑ j, normalizedEnergy U (X j)) := by
  obtain ⟨s, hsa, hsb, hs⟩ := exists_common_hermitian_threshold U X hX a b ha hab
  refine ⟨s, hsa, hsb, ?_⟩
  let d : ℝ := Fintype.card n
  let h : ℝ := Fintype.card k
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Fintype.card_pos (α := n)
  have hh : 0 < h := by
    dsimp [h]
    exact_mod_cast Fintype.card_pos (α := k)
  have hD : 0 < denom n k := by
    change 0 < 4 * h * d
    positivity
  have ht : 0 ≤ ∑ j, (Matrix.trace (X j)).re := by
    apply Finset.sum_nonneg
    intro j _
    rw [(hX j).isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    change 0 ≤ (hX j).isHermitian.eigenvalues i
    exact (hX j).eigenvalues_nonneg i
  simp only [normalizedEnergy, normalizedTrace, ← Finset.sum_div, ← mul_div_assoc]
  refine (div_le_div_of_nonneg_right hs hD.le).trans_eq ?_
  exact renormalize d h a _ _ hd hh ha ht

end Papers.LowTotalDegree.BCSHalting.ALTNormalizedCoarea
