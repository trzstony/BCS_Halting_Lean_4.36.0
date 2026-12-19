module

public import Papers.LowTotalDegree.BCSHalting.ALTGreedyIntertwine
public import Papers.LowTotalDegree.BCSHalting.ALTSignedMatrixFamily
import Mathlib.Tactic

/-! Summing the actual intertwiner defects in ALT (4.12). The edit
and commutator norms use the original matrices rather than bounds tracking
each index at a time. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTGreedyDefectSum

open Matrix Round SlofstraSixRows ALTNormalizedCoarea ALTMatrixCoarea
open ALTGreedyCorrection ALTGreedyClip ALTGreedyIntertwine ALTLowThreshold
open ALTTraceCoverage ALTProjectionThreshold ALTResolventOverlap ALTRectEnergy
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k I : Type} [Fintype d] [DecidableEq d] [Fintype k] [Fintype I]
local notation "M" => Matrix d d ℂ
local notation "comm" => ALTResolventAlgebra.commutator

theorem sum_left_contraction (V : I → M) (X : M)
    (hV : (∑ i, (V i)ᴴ * V i) ≤ 1) :
    (∑ i, ‖V i * X‖ ^ 2) ≤ ‖X‖ ^ 2 := by
  simp_rw [frobenius_sq_trace, Matrix.conjTranspose_mul]
  change (∑ i, traceR (Xᴴ * (V i)ᴴ * (V i * X))) ≤ traceR (Xᴴ * X)
  unfold traceR
  rw [← Complex.re_sum, ← Matrix.trace_sum]
  have hEq : (∑ i, Xᴴ * (V i)ᴴ * (V i * X)) =
      Xᴴ * (∑ i, (V i)ᴴ * V i) * X := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mul_assoc]
  rw [hEq]
  apply trace_mono_real
  simpa only [Matrix.mul_one] using ALTLowTransport.sandwich_mono X hV

theorem comm_inverse_norm (U : unitary M) (V : M) :
    ‖comm ((U : M)ᴴ) V‖ = ‖comm (U : M) V‖ := by
  let u : M := U
  have hU : u * uᴴ = 1 := Unitary.coe_mul_star_self U
  have hU' : uᴴ * u = 1 := Unitary.coe_star_mul_self U
  have hEq : uᴴ * (comm u V) * uᴴ = -comm uᴴ V := by
    unfold ALTResolventAlgebra.commutator
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc uᴴ u V, hU', Matrix.one_mul,
      ← Matrix.mul_assoc uᴴ V u, Matrix.mul_assoc (uᴴ * V) u uᴴ, hU, Matrix.mul_one]
    abel
  calc
    ‖comm uᴴ V‖ = ‖-comm uᴴ V‖ := (norm_neg _).symm
    _ = ‖uᴴ * (comm u V) * uᴴ‖ := congrArg norm hEq.symm
    _ = ‖comm u V‖ := by
      change ‖((star U : unitary M) : M) * (comm u V) * ((star U : unitary M) : M)‖ = _
      rw [frobenius_mul_unitary, frobenius_unitary_mul]

theorem inverse_edit_norm (U W : unitary M) :
    ‖(U : M)ᴴ - (W : M)ᴴ‖ ^ 2 = ‖(U : M) - (W : M)‖ ^ 2 := by
  rw [← Matrix.conjTranspose_sub, rect_adj_sq]

theorem single_intertwining_budget (U W : unitary M) (V : I → M)
    (hV : (∑ i, (V i)ᴴ * V i) ≤ 1) :
    (∑ i, (‖plus U W (V i)‖ ^ 2 + ‖minus U W (V i)‖ ^ 2)) ≤
      4 * (∑ i, ‖comm (U : M) (V i)‖ ^ 2) + 4 * ‖(U : M) - (W : M)‖ ^ 2 := by
  let u : M := U
  let w : M := W
  have hP (i : I) : plus u w (V i) = comm u (V i) + V i * (u - w) := by
    unfold plus ALTResolventAlgebra.commutator
    rw [Matrix.mul_sub]
    abel
  have hN (i : I) : minus u w (V i) = comm uᴴ (V i) + V i * (uᴴ - wᴴ) := by
    unfold minus ALTResolventAlgebra.commutator
    rw [Matrix.mul_sub]
    abel
  have hUpper (i : I) :
      ‖plus u w (V i)‖ ^ 2 + ‖minus u w (V i)‖ ^ 2 ≤
        4 * ‖comm u (V i)‖ ^ 2 + 2 * ‖V i * (u - w)‖ ^ 2 +
          2 * ‖V i * (uᴴ - wᴴ)‖ ^ 2 := by
    rw [hP, hN]
    have h1 := norm_add_sq (comm u (V i)) (V i * (u - w))
    have h2 := norm_add_sq (comm uᴴ (V i)) (V i * (uᴴ - wᴴ))
    rw [show ‖comm uᴴ (V i)‖ = ‖comm u (V i)‖ from comm_inverse_norm U (V i)] at h2
    linarith only [h1, h2]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hUpper i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hp := sum_left_contraction V (u - w) hV
  have hn := sum_left_contraction V (uᴴ - wᴴ) hV
  rw [show ‖uᴴ - wᴴ‖ ^ 2 = ‖u - w‖ ^ 2 from inverse_edit_norm U W] at hn
  change _ ≤ 4 * (∑ i, ‖comm u (V i)‖ ^ 2) + 4 * ‖u - w‖ ^ 2
  rw [Finset.sum_add_distrib]
  linarith only [h, hp, hn]

theorem defect_sum [Nonempty d] [Nonempty k] (U W : k → unitary M) (V : I → M)
    (hV : (∑ i, (V i)ᴴ * V i) ≤ 1) :
    (∑ i, defect U W (V i)) ≤ 8 * (∑ i, normalizedEnergy U (V i)) +
      (2 / (Fintype.card k : ℝ)) *
        (∑ j, ‖(U j : M) - (W j : M)‖ ^ 2 / Fintype.card d) := by
  let A (j : k) (i : I) := ‖plus (U j) (W j) (V i)‖ ^ 2 + ‖minus (U j) (W j) (V i)‖ ^ 2
  let B (j : k) (i : I) := ‖comm (U j : M) (V i)‖ ^ 2
  let C (j : k) := ‖(U j : M) - (W j : M)‖ ^ 2
  let h := (Fintype.card k : ℝ)
  let n := (Fintype.card d : ℝ)
  have hd : 0 < n := by unfold n; positivity
  have hk : 0 < h := by unfold h; positivity
  have hp : (∑ j, ∑ i, A j i) ≤ 4 * (∑ j, ∑ i, B j i) + 4 * (∑ j, C j) := by
    have h' := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      single_intertwining_budget (U j) (W j) V hV
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h'
    exact h'
  change (∑ i, (∑ j, A j i) / (2 * h * n)) ≤
    8 * (∑ i, (∑ j, B j i) / (4 * h * n)) + (2 / h) * ∑ j, C j / n
  rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
  rw [show (∑ i, ∑ j, A j i) = ∑ j, ∑ i, A j i from Finset.sum_comm,
      show (∑ i, ∑ j, B j i) = ∑ j, ∑ i, B j i from Finset.sum_comm]
  refine (div_le_div_of_nonneg_right hp (by positivity)).trans_eq ?_
  field_simp
  ring


theorem corrected_defect_sum [Nonempty d] [Nonempty k] (U W : k → unitary M)
    (R : M) (κ α η : ℝ) (m : ℕ) (hκ : 0 < κ)
    (K : CorrectedFamily U R κ α η m) :
    (∑ i, (defect U W (K.partialIsometries i) +
        2 * normalizedTrace ((1 - lowCut (K.states i.val).val (κ / 512)) *
          (K.partialIsometries i * (K.partialIsometries i)ᴴ)))) ≤
      9600 * η ^ 2 + (2 / (Fintype.card k : ℝ)) *
        (∑ j, ‖(U j : M) - (W j : M)‖ ^ 2 / Fintype.card d) +
          6 * (κ / 512)⁻¹ ^ 2 * η := by
  let V := K.partialIsometries
  have hS : IsProj (∑ i, (V i)ᴴ * V i) :=
    ALTSignedMatrixFamily.total_proj _ (fun i => (K.projections i).1) K.orthogonal
  have hd := defect_sum U W V hS.le_one
  have he := corrected_escape_sum U R κ α η m hκ K
  have hV := K.energy
  change (∑ i, normalizedEnergy U (V i)) ≤ _ at hV
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [hd, he, hV]

end Papers.LowTotalDegree.BCSHalting.ALTGreedyDefectSum
