module

public import Papers.LowTotalDegree.CutEnergyFunctional
import Mathlib.Tactic

/-! Energy comparison for powers of the compressed transfer map. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

variable {n d ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype d] [DecidableEq d]
  [Fintype ι]

set_option linter.unusedDecidableInType false

omit [DecidableEq n] [Nonempty n] [Fintype d] [DecidableEq d] [Fintype ι] in
lemma ip_hvec_eq_trace (X Y : Matrix n n ℂ) :
    ip (hvec X) (hvec Y) = (Xᴴ * Y).trace := by
  simp only [ip, hvec, dotProduct, Pi.star_apply, Fintype.sum_prod_type, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
  exact Finset.sum_comm

/-- Compare the dissipation quadratic forms of a transfer and its composition power. -/
theorem transfer_pow_quadratic {I : Type*} [Fintype I] {w : I → ℝ} {Z : I → Matrix n n ℂ}
    (hZ : ∀ i, (Z i).IsHermitian) (hp : (transferMatrix w Z).PosSemidef)
    (h1 : (1 - transferMatrix w Z).PosSemidef) (r : ℕ) (X : Matrix n n ℂ) :
    (Xᴴ * X).trace.re - (Xᴴ * ofChoi (compPow (averageCheckMap w Z) r) X).trace.re ≤
      (r : ℝ) * ((Xᴴ * X).trace.re - (Xᴴ * ofChoi (averageCheckMap w Z) X).trace.re) := by
  have h := re_qf_nonneg (transfer_pow_order hp h1 r) (hvec X)
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.re_ofReal_mul] at h
  change 0 ≤ (r : ℝ) * ((ip (hvec X) (hvec X)).re -
    (ip (hvec X) (transferMatrix w Z *ᵥ hvec X)).re) -
    ((ip (hvec X) (hvec X)).re - (ip (hvec X) ((transferMatrix w Z) ^ r *ᵥ hvec X)).re) at h
  rw [transferMatrix_vec hZ, transferMatrix_pow_vec hZ] at h
  simp only [ip_hvec_eq_trace] at h
  linarith

/-- Energy comparison on the cut for the particular compressed transfer of the paper. -/
theorem Setup.cutTransfer_energy_compare (S : Setup d ι) (V : Matrix d n ℂ)
    (hV : Vᴴ * V = 1) (r : ℕ) :
    let Z := S.cutProjection V
    let w : ι × Bool → ℝ := fun i => S.ν i.1
    let D := averageCheckMap w Z
    let q := S.cutCorr V (atomChoi (1 : Matrix n n ℂ))
    2 * S.cutEnergy V (compPow D r) ≤ 1 - q +
      (r : ℝ) * (q - (mass D - 2 * S.cutEnergy V D)) := by
  let w : ι × Bool → ℝ := fun i => S.ν i.1
  let Z := S.cutProjection V
  let D := averageCheckMap w Z
  let Q := atomChoi (1 : Matrix n n ℂ)
  have hw (i : ι × Bool) : 0 ≤ w i := S.ν_nonneg i.1
  have hZ (i : ι × Bool) : (Z i).IsHermitian := (S.cutProjection_psd V i).isHermitian
  obtain ⟨hP, h1⟩ := S.cutTransfer_contraction V hV
  have hD := averageCheckMap_pos hw Z
  have hD1 : ChoiMap.Adm D := by
    unfold ChoiMap.Adm D
    rw [ofChoi_averageCheckMap w hZ]
    simpa only [Matrix.mul_one] using S.sum_cutProjection_sq_le V hV
  have hQ (X : Matrix n n ℂ) : ofChoi Q X = X := by simp [Q, atomChoi, ofChoi_vec]
  have hm : mass (compPow D r) ≤ 1 := by
    have h := compPow_adm hD hD1 r
    have ht := Complex.nonneg_iff.mp (PosSemidef.trace_nonneg h)
    simp only [trace_sub, trace_one, Complex.sub_re, Complex.natCast_re] at ht
    exact (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr (sub_nonneg.mp ht.1)
  have hi (i : ι) :
      ((S.cutObservable V i) * ofChoi Q (S.cutObservable V i)).trace.re -
        ((S.cutObservable V i) * ofChoi (compPow D r) (S.cutObservable V i)).trace.re ≤
      (r : ℝ) * (((S.cutObservable V i) * ofChoi Q (S.cutObservable V i)).trace.re -
        ((S.cutObservable V i) * ofChoi D (S.cutObservable V i)).trace.re) := by
    rw [hQ]
    have h := transfer_pow_quadratic hZ hP h1 r (S.cutObservable V i)
    rwa [(S.cutObservable_isHermitian V i).eq] at h
  have hs := sum_le_sum (fun i (_ : i ∈ univ) =>
    mul_le_mul_of_nonneg_left (hi i) (S.ν_nonneg i))
  have hc : S.cutCorr V Q - S.cutCorr V (compPow D r) ≤
      (r : ℝ) * (S.cutCorr V Q - S.cutCorr V D) := by
    unfold Setup.cutCorr
    rw [← sub_div, ← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hs' := hs
    simp only [mul_sub, ← mul_assoc, mul_comm (r : ℝ)] at hs'
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib] at hs'
    simpa only [mul_comm (r : ℝ)] using hs'
  change 2 * S.cutEnergy V (compPow D r) ≤ 1 - S.cutCorr V Q +
    (r : ℝ) * (S.cutCorr V Q - (mass D - 2 * S.cutEnergy V D))
  unfold Setup.cutEnergy
  linarith only [hc, hm]

end Papers.LowTotalDegree.Joint
