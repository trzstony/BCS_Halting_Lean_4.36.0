module

public import Papers.LowTotalDegree.BCSHalting.ALTGreedyClip
import Mathlib.Tactic

/-! Transfer the transported local expansion to a comparison unitary
tuple, retaining the genuine two-sided intertwining error of (4.12). -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTGreedyIntertwine

open Matrix Round ALTNormalizedCoarea ALTMatrixCoarea ALTLowThreshold ALTGreedyClip
open ALTRectEnergy ALTGreedyCorrection
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty d] [Nonempty k]
local notation "M" => Matrix d d ℂ

def plus (u w V : M) : M := u * V - V * w

def minus (u w V : M) : M := uᴴ * V - V * wᴴ

def defect (U W : k → unitary M) (V : M) : ℝ :=
  (∑ j, (‖plus (U j) (W j) V‖ ^ 2 + ‖minus (U j) (W j) V‖ ^ 2)) /
    (2 * (Fintype.card k : ℝ) * Fintype.card d)

omit [DecidableEq d] [Nonempty d] in
theorem local_commutator (u w V Q : M) :
    u * (V * Q * Vᴴ) - (V * Q * Vᴴ) * u =
        V * (w * Q - Q * w) * Vᴴ +
          (plus u w V * Q * Vᴴ - V * Q * (minus u w V)ᴴ) := by
  unfold plus minus
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  noncomm_ring

omit [Nonempty d] in
theorem local_energy_le (u w V Q : M) (hV : IsProj (Vᴴ * V)) (hQ : IsProj Q) :
    ‖u * (V * Q * Vᴴ) - (V * Q * Vᴴ) * u‖ ^ 2 ≤
      2 * ‖w * Q - Q * w‖ ^ 2 + 4 * (‖plus u w V‖ ^ 2 + ‖minus u w V‖ ^ 2) := by
  let A := w * Q - Q * w
  let X := plus u w V
  let Y := minus u w V
  have hVs := hV.one_sub.posSemidef
  have hQs := hQ.one_sub.posSemidef
  have h1 : ‖V * A * Vᴴ‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    refine (rect_right_mul_sq_le (V * A) Vᴴ ?_).trans (rect_left_mul_sq_le V A hVs)
    simpa only [Matrix.conjTranspose_conjTranspose] using hVs
  have h2 : ‖X * Q * Vᴴ‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    refine (rect_right_mul_sq_le (X * Q) Vᴴ ?_).trans
      (rect_right_mul_sq_le X Q (by simpa only [hQ.1, hQ.2] using hQs))
    simpa only [Matrix.conjTranspose_conjTranspose] using hVs
  have h3 : ‖V * Q * Yᴴ‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
    rw [Matrix.mul_assoc, ← rect_adj_sq Y]
    exact (rect_left_mul_sq_le V _ hVs).trans
      (rect_left_mul_sq_le Q _ (by simpa only [hQ.1, hQ.2] using hQs))
  rw [local_commutator]
  change ‖V * A * Vᴴ + (X * Q * Vᴴ - V * Q * Yᴴ)‖ ^ 2 ≤ _
  have h₀ := norm_add_sq (V * A * Vᴴ) (X * Q * Vᴴ - V * Q * Yᴴ)
  have h₁ := norm_add_sq (X * Q * Vᴴ) (-(V * Q * Yᴴ))
  rw [← sub_eq_add_neg, norm_neg] at h₁
  change _ ≤ 2 * ‖A‖ ^ 2 + 4 * (‖X‖ ^ 2 + ‖Y‖ ^ 2)
  linarith only [h₀, h₁, h1, h2, h3]

theorem compare_energy (U W : k → unitary M) (V Q : M)
    (hV : IsProj (Vᴴ * V)) (hQ : IsProj Q) :
    normalizedEnergy U (V * Q * Vᴴ) ≤ 2 * normalizedEnergy W Q + 2 * defect U W V := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    local_energy_le (U j) (W j) V Q hV hQ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  unfold normalizedEnergy energy defect denom
  have hd : 0 < (Fintype.card d : ℝ) := by positivity
  have hk : 0 < (Fintype.card k : ℝ) := by positivity
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

theorem corrected_almost_expansion (U W : k → unitary M) (R : M)
    (κ α η : ℝ) (m : ℕ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (K : CorrectedFamily U R κ α η m) (i : Fin m) (Q : M)
    (hQ : IsProj Q) (hQV : Q ≤ (K.partialIsometries i)ᴴ * K.partialIsometries i)
    (hQr : 2 * Q.rank ≤ ((K.partialIsometries i)ᴴ * K.partialIsometries i).rank) :
    (κ / 1024) * normalizedTrace Q -
      (defect U W (K.partialIsometries i) +
        2 * normalizedTrace ((1 - lowCut (K.states i.val).val (κ / 512)) *
          (K.partialIsometries i * (K.partialIsometries i)ᴴ))) ≤ normalizedEnergy W Q := by
  have hA := corrected_small_expansion U R κ α η m hκ hκ' K i Q hQ hQV hQr
  have hB := compare_energy U W (K.partialIsometries i) Q (K.projections i).1 hQ
  have hC := escaped_trace_nonneg (lowCut (K.states i.val).val (κ / 512))
    (K.partialIsometries i * (K.partialIsometries i)ᴴ)
    (lowCut_isProj _ (K.states i.val).property.isHermitian _) (K.projections i).2
  linarith only [hA, hB, hC]

end Papers.LowTotalDegree.BCSHalting.ALTGreedyIntertwine
