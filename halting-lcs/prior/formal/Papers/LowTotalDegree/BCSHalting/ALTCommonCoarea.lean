module

public import Papers.LowTotalDegree.BCSHalting.ALTHermitianCoarea
public import Papers.LowTotalDegree.BCSHalting.ALTActiveWeight
import Mathlib.Tactic

/-! One common interval threshold controls the sum of the energies of
a family of unrelated positive matrices. All eigenbases may differ. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCommonCoarea

open Finset Matrix
open ALTMatrixCoarea ALTSpectralCoarea ALTHermitianCoarea
open scoped ComplexOrder

variable {J n k : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n] [Fintype k]

def flatWeight (U : J → k → unitary (Matrix n n ℂ)) (x : (J × n) × (J × n)) : ℝ :=
  if x.1.1 = x.2.1 then weights (U x.1.1) (x.1.2, x.2.2) else 0

omit [Fintype J] in
theorem weight_nonneg (U : J → k → unitary (Matrix n n ℂ)) (x : (J × n) × (J × n)) :
    0 ≤ flatWeight U x := by
  unfold flatWeight
  split
  · exact weights_nonneg _ _
  · exact le_rfl

theorem flatWeight_sum (U : J → k → unitary (Matrix n n ℂ)) (f : (J × n) → (J × n) → ℝ) :
    (∑ x : (J × n) × (J × n), flatWeight U x * f x.1 x.2) =
      ∑ j, ∑ i, ∑ l, weights (U j) (i, l) * f (j, i) (j, l) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [flatWeight, ite_mul]

theorem flatWeight_row (U : J → k → unitary (Matrix n n ℂ)) (x : J × n) :
    (∑ y : J × n, flatWeight U (x, y)) = Fintype.card k := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simpa [flatWeight, eq_comm] using weights_row (U x.1) x.2

theorem flatWeight_col (U : J → k → unitary (Matrix n n ℂ)) (y : J × n) :
    (∑ x : J × n, flatWeight U (x, y)) = Fintype.card k := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simpa [flatWeight] using weights_col (U y.1) y.2

theorem flat_energy (U : J → k → unitary (Matrix n n ℂ)) (v : J → n → ℝ) :
    quadratic (flatWeight U) (fun x => v x.1 x.2) =
      ∑ j, energy (U j) (BaseSchmidtMismatch.weight (v j)) := by
  unfold quadratic
  rw [flatWeight_sum U (fun x y => (v x.1 x.2 - v y.1 y.2)^2)]
  simp only [diagonal_energy, quadratic, Fintype.sum_prod_type]

theorem flat_cut (U : J → k → unitary (Matrix n n ℂ)) (v : J → n → ℝ) (s : ℝ) :
    boundary (flatWeight U) (cut (fun x : J × n => v x.1 x.2) s) =
      ∑ j, energy (U j) (BaseSpectralCutEstimate.cut (cut (v j) s)) := by
  unfold boundary
  rw [flatWeight_sum U (fun x y =>
    |BaseSpectralLayer.bit (cut (fun x => v x.1 x.2) s) x -
      BaseSpectralLayer.bit (cut (fun x => v x.1 x.2) s) y|)]
  simp only [cut_energy, boundary, Fintype.sum_prod_type]
  simp only [BaseSpectralLayer.bit, cut, Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq J] in
theorem exists_common_diagonal_threshold (U : J → k → unitary (Matrix n n ℂ))
    (v : J → n → ℝ) (hV : ∀ j i, 0 ≤ v j i) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ s, a < s ∧ s ≤ b ∧
      (b - a) * (∑ j, energy (U j) (BaseSpectralCutEstimate.cut (cut (v j) s))) ≤
        √(2 * (Fintype.card k : ℝ) * ((∑ j, ∑ i, v j i) / a)) *
        √(∑ j, energy (U j) (BaseSchmidtMismatch.weight (v j))) := by
  classical
  let v' (x : J × n) := v x.1 x.2
  obtain ⟨s, hsa, hsb, h⟩ :=
    exists_threshold (flatWeight U) (weight_nonneg U) v' a b hab
  refine ⟨s, hsa, hsb, ?_⟩
  have hMass := ALTActiveWeight.mass_bound (flatWeight U) (weight_nonneg U) v'
    (fun x => hV x.1 x.2) a ha (Fintype.card k) (by positivity)
    (fun i => (flatWeight_row U i).le) (fun j => (flatWeight_col U j).le)
  rw [Fintype.sum_prod_type] at hMass
  change activeMass (flatWeight U) v' a ≤
    2 * (Fintype.card k : ℝ) * ((∑ j, ∑ i, v j i) / a) at hMass
  rw [flat_cut, flat_energy] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMass) (Real.sqrt_nonneg _))

omit [DecidableEq J] in
theorem exists_common_hermitian_threshold (U : k → unitary (Matrix n n ℂ))
    (X : J → Matrix n n ℂ) (hX : ∀ j, (X j).PosSemidef)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ s, a < s ∧ s ≤ b ∧
      (b-a) * (∑ j, energy U (spectralCut (hX j).isHermitian s)) ≤
        √(2 * (Fintype.card k : ℝ) * ((∑ j, (Matrix.trace (X j)).re) / a)) *
        √(∑ j, energy U (X j)) := by
  let B (j : J) := (hX j).isHermitian.eigenvectorUnitary
  let v (j : J) := (hX j).isHermitian.eigenvalues
  obtain ⟨s, hsa, hsb, hs⟩ := exists_common_diagonal_threshold
    (fun j => pull (B j) U) v (fun j i => (hX j).eigenvalues_nonneg i) a b ha hab
  refine ⟨s, hsa, hsb, ?_⟩
  have hE (j : J) :
      energy U (X j) = energy (pull (B j) U) (BaseSchmidtMismatch.weight (v j)) := by
    have he : X j = basis (B j) (BaseSchmidtMismatch.weight (v j)) :=
      (hX j).isHermitian.spectral_theorem
    rw [he, transported_energy]
  have hP (j : J) : energy U (spectralCut (hX j).isHermitian s) =
      energy (pull (B j) U) (BaseSpectralCutEstimate.cut (cut (v j) s)) := by
    unfold spectralCut
    exact transported_energy (B j) U _
  have hTr (j : J) : (Matrix.trace (X j)).re = ∑ i, v j i := by
    rw [(hX j).isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp [v]
  simpa only [hP, hTr, hE] using hs

end Papers.LowTotalDegree.BCSHalting.ALTCommonCoarea
