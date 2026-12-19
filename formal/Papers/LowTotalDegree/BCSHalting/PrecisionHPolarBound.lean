module

public import Papers.LowTotalDegree.BCSHalting.PrecisionHPolar
import Mathlib.Tactic

/-! The raw local H-SOS inequality is unchanged in its leading
coefficient after polar replacement. The extra slack depends only on
the common local P and H error bounds, not on the number of words. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHPolarBound

open Matrix Finset MatrixMachineWitness MatrixGroupGeneration MatrixSOSKazhdanInputs
open PrecisionHLocal PrecisionHPolar PrecisionFiniteCompiler PrecisionColumnLocal
open CornerLocalConjugation CornerWordTransport EffectiveConjugationError PolarCornerError
open PrimitiveGaussianCodes
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {m : Type} [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m ℂ

private theorem projection_complement {Q : M} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    (1 - Q).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
  have he : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
    simp [conjTranspose_sub, hQ.eq, sub_mul, mul_sub, hQQ]
  rwa [he] at h

private theorem norm_cap {Q : M} (X : Test Q) (ht : 0 < Q.trace.re) (U : M)
    (h₁ : (1 - Uᴴ * U).PosSemidef) (h₂ : (1 - U * Uᴴ).PosSemidef) :
    locNorm Q U X.val ≤ 2 := by
  have hT := (Complex.nonneg_iff.mp X.gram.trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re, ← norm_sq_gram] at hT
  have hX := Real.le_sqrt_of_sq_le (sub_nonneg.mp hT)
  have hc : ‖CornerLocalConjugation.comm U X.val‖ ≤ 2 * ‖X.val‖ := by
    unfold CornerLocalConjugation.comm
    exact (norm_sub_le _ _).trans
      (by rw [two_mul]; exact add_le_add (left_contraction U _ h₁) (right_contraction U _ h₂))
  unfold locNorm
  exact (div_le_iff₀ (Real.sqrt_pos.2 ht)).2
    (hc.trans (mul_le_mul_of_nonneg_left hX (by norm_num)))

private theorem cap_raw {Q : M} (X : Test Q) (ht : 0 < Q.trace.re) (U : unitary M) :
    locNorm Q U.val X.val ≤ 2 := by
  apply norm_cap X ht U.val
  · change (1 - star (U : M) * (U : M)).PosSemidef
    rw [Unitary.coe_star_mul_self U, sub_self]
    exact Matrix.PosSemidef.zero
  · change (1 - (U : M) * (↑(star U) : M)).PosSemidef
    rw [Unitary.coe_mul_star_self U, sub_self]
    exact Matrix.PosSemidef.zero

private theorem cap_polar {Q : M} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (X : Test Q)
    (ht : 0 < Q.trace.re) (V : CornerUnitary Q) :
    locNorm Q V.val X.val ≤ 2 := by
  apply norm_cap X ht V.val
  · rw [V.gram]
    exact projection_complement hQ hQQ
  · rw [V.cogram]
    exact projection_complement hQ hQQ

private theorem square_shift {x y e : ℝ} (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y)
    (hx : x ≤ 2) (hy : y ≤ 2) (h : |x - y| ≤ e) : |x ^ 2 - y ^ 2| ≤ 4 * e := by
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul,
    abs_of_nonneg (add_nonneg hx₀ hy₀)]
  calc
    _ ≤ e * 4 := mul_le_mul h (by linarith only [hx, hy]) (add_nonneg hx₀ hy₀)
      ((abs_nonneg _).trans h)
    _ = _ := mul_comm _ _

private theorem hGenerator_coord {n : ℕ} (U : Letter (n + 1) → unitary M)
    (j : Fin (hGenerators (n + 1)).length) :
    ∃ t : HLetter (n + 1), measuredH U j = U (hLabel (n + 1) t) := by
  obtain ⟨t, _, ht⟩ := List.mem_map.mp (List.get_mem (hGenerators (n + 1)) j)
  refine ⟨t, ?_⟩
  simp only [measuredH, ← ht, MatrixRationalSOSSearch.relabel, List.map_cons, List.map_nil,
    HaltingGroupWitness.value_cons, HaltingGroupWitness.value_nil,
    Bool.false_eq_true, ite_false, mul_one]

set_option maxHeartbeats 1000000 in
-- Retain the same coefficient C while comparing two entire fixed-generator energies.
theorem bound_after_polars [Nonempty m] {n : ℕ} (U : Letter (n + 1) → unitary M)
    {Q : M} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (ht : 0 < Q.trace.re)
    (g : HaltingGroupWitness.Word (PLetter (n + 1))) (j : Fin (hGenerators (n + 1)).length)
    (X : Test Q) (P : CornerUnitary Q) (H : Fin (hGenerators (n + 1)).length → CornerUnitary Q)
    (C ρ ε δ : ℝ)
    (hρ : ∀ t, localErr U C g t X.val ≤ CornerWordLocalEnvelope.mass Q * ρ)
    (hP : ‖(PrecisionTripleBudget.measured n U g).val * Q - P.val‖ /
      Real.sqrt Q.trace.re ≤ ε)
    (hH : ∀ t, ‖(measuredH U t).val * Q - (H t).val‖ / Real.sqrt Q.trace.re ≤ δ) :
    locNorm Q (P.val * (H j).val * P.valᴴ) X.val ^ 2 ≤
      C * (∑ t, locNorm Q (H t).val X.val ^ 2) +
        (ρ + (16 * ε + 8 * δ) + |C| * ((hGenerators (n + 1)).length : ℝ) * (8 * δ)) := by
  obtain ⟨t, htj⟩ := hGenerator_coord U j
  let T := measuredTarget U g t
  let V := product (product P (H j)) (adjointCorner hQ P)
  have htarget : (T : M) = (PrecisionTripleBudget.measured n U g).val *
      (measuredH U j).val * (PrecisionTripleBudget.measured n U g).valᴴ := by
    unfold T
    rw [measured_target_eq, ← htj]
    rfl
  have hclose : |locNorm Q T.val X.val - locNorm Q V.val X.val| ≤ 4 * ε + 2 * δ := by
    rw [htarget]
    exact conjugate_polar_error Q hQ hQQ X _ _ _ _ ε δ hP (hH j)
  have hsq := square_shift (locNorm_nonneg _ _ _) (locNorm_nonneg _ _ _)
    (cap_raw X ht T) (cap_polar hQ hQQ X ht V) hclose
  have hsg (j : Fin (hGenerators (n + 1)).length) :
      |locNorm Q (measuredH U j).val X.val ^ 2 - locNorm Q (H j).val X.val ^ 2| ≤ 8 * δ :=
    (square_shift (locNorm_nonneg _ _ _) (locNorm_nonneg _ _ _)
      (cap_raw X ht _) (cap_polar hQ hQQ X ht _)
      (polar_error_both hQ hQQ ht _ _ X δ (hH j))).trans_eq (by ring)
  let D := ∑ j, locNorm Q (measuredH U j).val X.val ^ 2
  let E := ∑ j, locNorm Q (H j).val X.val ^ 2
  let d : ℝ := ((hGenerators (n + 1)).length : ℝ)
  have hDE : |D - E| ≤ d * (8 * δ) := by
    dsimp only [D, E, d]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |locNorm Q (measuredH U j).val X.val ^ 2 - locNorm Q (H j).val X.val ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (hGenerators (n + 1)).length, 8 * δ :=
        Finset.sum_le_sum fun j _ => hsg j
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hCE : C * D ≤ C * E + |C| * d * (8 * δ) := by
    have ht : C * (D - E) ≤ |C| * (d * (8 * δ)) := calc
      _ ≤ |C * (D - E)| := le_abs_self _
      _ = |C| * |D - E| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hDE (abs_nonneg _)
    linarith only [ht, show |C| * (d * (8 * δ)) = |C| * d * (8 * δ) from
      (mul_assoc _ _ _).symm, mul_sub C D E]
  have hraw := raw_local_norm U ht X C ρ g t (hρ t)
  change locNorm Q T.val X.val ^ 2 ≤ C * D + ρ at hraw
  change locNorm Q V.val X.val ^ 2 ≤ C * E + _
  linarith only [(abs_le.mp hsq).1, hraw, hCE]

end Papers.LowTotalDegree.BCSHalting.PrecisionHPolarBound
