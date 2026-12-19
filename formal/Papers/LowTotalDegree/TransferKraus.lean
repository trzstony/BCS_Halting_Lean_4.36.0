module

public import Papers.LowTotalDegree.TransferCutMass
public import Papers.LowTotalDegree.CheckEnergy
public import Papers.LowTotalDegree.SpectralCut
import Mathlib.Tactic

/-! One-step Kraus energy for the intervening compressed transfer map. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.Setup

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

variable {d n ι : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype n] [DecidableEq n]
  [Nonempty n] [Fintype ι]
variable (S : Setup d ι) (V : Matrix d n ℂ)

set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

/-- The ambient sign-projection Kraus operators, with the sampling weights absorbed. -/
noncomputable def signKraus (i : ι × Bool) : Matrix d d ℂ :=
  (√(S.ν i.1) : ℝ) • S.Pj i.1 i.2

lemma signKraus_adm : Adm (S.signKraus) := by
  classical
  have h (i : ι × Bool) : (S.signKraus i)ᴴ * S.signKraus i =
      (S.ν i.1 : ℂ) • S.Pj i.1 i.2 := by
    simp only [signKraus, rsmul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      S.Pj_herm, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (S.ν_nonneg i.1), S.Pj_mul_self]
  have hh (i : ι × Bool) : (S.signKraus i)ᴴ = S.signKraus i := by
    simp only [signKraus, rsmul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      S.Pj_herm]
  have hsum : ∑ i : ι × Bool, (S.ν i.1 : ℂ) • S.Pj i.1 i.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.smul_sum, S.sum_Pj]
    rw [← sum_smul, ← Complex.ofReal_sum, S.ν_sum, Complex.ofReal_one, one_smul]
  have h' (i : ι × Bool) : S.signKraus i * (S.signKraus i)ᴴ = (S.ν i.1 : ℂ) • S.Pj i.1 i.2 := by
    rw [hh i, ← h i, hh i]
  constructor
  · simp only [h, hsum, sub_self, PosSemidef.zero]
  · simp only [h', hsum, sub_self, PosSemidef.zero]

/-- The average energy of the original sign-projection family is at most epsilon/8. -/
theorem signKraus_energy_le {ε : ℝ}
    (hε : ∑ i, ∑ j, S.ν i * S.ν j *
      (hs (S.B i * S.B j - S.B j * S.B i) / Fintype.card d) ≤ ε) :
    S.energy (S.signKraus) ≤ ε / 8 := by
  classical
  have hSc (i : ι) (j : ι × Bool) :
      hs (S.cm i (S.signKraus j)) = S.ν j.1 * hs (S.cm i (S.Pj j.1 j.2)) := by
    simp only [signKraus, rsmul, cm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
      hs_real_smul, Real.sq_sqrt (S.ν_nonneg j.1)]
  simp only [S.energy_eq_cm, Fintype.sum_prod_type, hSc, ← Finset.mul_sum, S.sum_hs_cm_Pj]
  rw [Finset.sum_div]
  have hEff : (∑ i, (S.ν i * ∑ j, S.ν j * (hs (S.B i * S.B j - S.B j * S.B i) / 2)) /
      Fintype.card d) =
      (∑ i, ∑ j, S.ν i * S.ν j *
        (hs (S.B i * S.B j - S.B j * S.B i) / Fintype.card d)) / 2 := by
    simp only [Finset.mul_sum, Finset.sum_div]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hEff]
  linarith

/-- Weighted Kraus operators for the transfer map on the cut. -/
noncomputable def cutKraus (i : ι × Bool) : Matrix n n ℂ :=
  (√(S.ν i.1) : ℝ) • S.cutProjection V i

lemma cutKraus_choi : choi (S.cutKraus V) =
    averageCheckMap (fun j : ι × Bool => S.ν j.1) (S.cutProjection V) := by
  unfold choi averageCheckMap
  refine sum_congr rfl fun j _ => ?_
  have hvec : vecM (S.cutKraus V j) = (√(S.ν j.1) : ℂ) • hvec (S.cutProjection V j) := rfl
  rw [hvec, star_smul, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec,
    smul_smul, atomChoi]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (S.ν_nonneg j.1)]

lemma embed_cutKraus (i : ι × Bool) :
    cutEmbed V (S.cutKraus V i) = (V * Vᴴ) * (S.signKraus i * (V * Vᴴ)) := by
  simp only [cutEmbed, cutKraus, signKraus, cutProjection, rsmul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- One-step ambient Kraus energy from the two compressions and the sign-projection list. -/
theorem cutKraus_ambient_energy_le (hV : Vᴴ * V = 1) {ε : ℝ}
    (hε : ∑ i, ∑ j, S.ν i * S.ν j *
      (hs (S.B i * S.B j - S.B j * S.B i) / Fintype.card d) ≤ ε) :
    √(S.energy (fun i => cutEmbed V (S.cutKraus V i))) ≤
      √(ε / 8) + 2 * √(S.energy (fun _ : Unit => V * Vᴴ)) := by
  have hp : (V * Vᴴ).PosSemidef := posSemidef_self_mul_conjTranspose V
  have hp2 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  have hc : (1 - V * Vᴴ).PosSemidef := contr_adj (by rw [hV, sub_self]; exact PosSemidef.zero)
  have hm : (1 - (V * Vᴴ)ᴴ * (V * Vᴴ)).PosSemidef := by rwa [hp.isHermitian.eq, hp2]
  have hm' : (1 - (V * Vᴴ) * (V * Vᴴ)ᴴ).PosSemidef := by rwa [hp.isHermitian.eq, hp2]
  simp only [S.embed_cutKraus V]
  exact (S.sqrt_energy_sandwich_le (adm_single hm hm') S.signKraus_adm).trans
    (add_le_add_left (Real.sqrt_le_sqrt (S.signKraus_energy_le hε)) _)

/-- The cut's common error budget in the normalization of the source paper. -/
noncomputable def etaCut (ε ζ : ℝ) : ℝ :=
  (Fintype.card d : ℝ) * (S.energy (fun _ : Unit => V * Vᴴ) + √ε + ζ) / Fintype.card n

/-- The transfer energy is at most nine times the cut's error budget. -/
theorem cutTransfer_sqrt_energy_le (hV : Vᴴ * V = 1) {A ε ζ : ℝ}
    (hR : S.Rob A ε ζ) (hε1 : ε ≤ 1) (hζ : 0 ≤ ζ) :
    √(S.cutEnergy V (averageCheckMap (fun j : ι × Bool => S.ν j.1) (S.cutProjection V))) ≤
      3 * √(S.etaCut V ε ζ) := by
  have hd : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  let q : ℝ := (Fintype.card d : ℝ) / Fintype.card n
  let ep := S.energy (fun _ : Unit => V * Vᴴ)
  have hq : 0 ≤ q := div_nonneg hd hn.le
  have hB : S.betaCut V = q * ep := by
    unfold betaCut q ep
    ring
  have hEta : S.etaCut V ε ζ = q * (ep + √ε + ζ) := by
    unfold etaCut q ep
    ring
  have hEp : 0 ≤ ep := S.energy_nonneg _
  have hB_le : S.betaCut V ≤ S.etaCut V ε ζ := by
    rw [hB, hEta]
    apply mul_le_mul_of_nonneg_left _ hq
    linarith [Real.sqrt_nonneg ε]
  have hε0 : 0 ≤ ε := S.comm_error_nonneg hR.comm
  have he₁ : ε ≤ √ε := by
    have he' := Real.sqrt_le_sqrt hε1
    rw [Real.sqrt_one] at he'
    nlinarith [Real.sq_sqrt hε0, Real.sqrt_nonneg ε]
  have hε' : q * (ε / 8) ≤ S.etaCut V ε ζ := by
    rw [hEta]
    apply mul_le_mul_of_nonneg_left _ hq
    linarith
  have he := S.cutEnergy_kraus_scaled V hV (S.cutKraus V)
  rw [S.cutKraus_choi V] at he
  have he' := congrArg (fun x : ℝ => x / Fintype.card n) he
  rw [mul_div_cancel_left₀ _ hn.ne'] at he'
  rw [show (Fintype.card d : ℝ) * _ / Fintype.card n = q *
      S.energy (fun i => cutEmbed V (S.cutKraus V i)) by dsimp [q]; ring] at he'
  rw [he', Real.sqrt_mul hq]
  calc
    _ ≤ √q * (√(ε / 8) + 2 * √ep) :=
      mul_le_mul_of_nonneg_left (S.cutKraus_ambient_energy_le V hV hR.comm) (Real.sqrt_nonneg _)
    _ = √(q * (ε / 8)) + 2 * √(S.betaCut V) := by
      rw [hB, Real.sqrt_mul hq, Real.sqrt_mul hq]
      ring
    _ ≤ _ := by
      have hp := Real.sqrt_le_sqrt hε'
      have hb := Real.sqrt_le_sqrt hB_le
      linarith

/-- The source's energy bound on the intervening power, derived using the actual cut maps. -/
theorem cutTransfer_power_energy_le (hV : Vᴴ * V = 1) {A ε ζ : ℝ}
    (hR : S.Rob A ε ζ) (hε1 : ε ≤ 1) (hζ : 0 ≤ ζ) {r : ℕ} (hr : 1 ≤ r) :
    let D := averageCheckMap (fun j : ι × Bool => S.ν j.1) (S.cutProjection V)
    S.cutEnergy V (compPow D r) ≤ 11 * (r : ℝ) * S.etaCut V ε ζ := by
  let D := averageCheckMap (fun j : ι × Bool => S.ν j.1) (S.cutProjection V)
  change S.cutEnergy V (compPow D r) ≤ _
  have hb0 : 0 ≤ S.betaCut V := by
    unfold betaCut
    positivity [S.energy_nonneg (fun _ : Unit => V * Vᴴ)]
  have hbeta : S.betaCut V ≤ S.etaCut V ε ζ := by
    unfold etaCut betaCut
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
    linarith [Real.sqrt_nonneg ε]
  have hZ0 : 0 ≤ S.cutEnergy V D := by
    have he := S.cutEnergy_kraus_scaled V hV (S.cutKraus V)
    rw [S.cutKraus_choi V] at he
    have he' : 0 ≤ (Fintype.card n : ℝ) * S.cutEnergy V D :=
      he.symm ▸ mul_nonneg (Nat.cast_nonneg _) (S.energy_nonneg _)
    exact nonneg_of_mul_nonneg_right he' (by exact_mod_cast Fintype.card_pos)
  have h := S.cutTransfer_energy_compare V hV r
  dsimp only at h
  rw [S.cutCorr_unit V hV, S.transfer_mass_eq_one_sub_beta V hV] at h
  have ht : 2 * S.cutEnergy V (compPow D r) ≤
      2 * S.betaCut V + (r : ℝ) * (2 * S.cutEnergy V D - S.betaCut V) := by
    convert h using 1
    ring
  have h22 := twoT_energy (show (1 : ℝ) ≤ r by exact_mod_cast hr) hb0 hbeta hZ0
    (S.cutTransfer_sqrt_energy_le V hV hR hε1 hζ) ht
  linarith only [h22]

end Papers.LowTotalDegree.Joint.Setup
