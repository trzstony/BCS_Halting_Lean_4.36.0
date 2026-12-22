module

public import Papers.LowTotalDegree.ExactGapFixedPoint
import Mathlib.Tactic

/-! Energy and retained Hilbert–Schmidt mass under the fixed-point projection. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.Setup

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (S : Setup d ι)
local notation "M" => Matrix d d ℂ

lemma gapFixed_trace (X : M) :
    hs (S.gapFixed X) = (Xᴴ * S.gapFixed X).trace.re := by
  have h := congrArg Complex.re (nsq_mulVec' S.gapE (hvec X))
  rw [Complex.ofReal_re, S.gapE_herm.eq, S.gapE_sq] at h
  change nsq (hvec (S.gapFixed X)) = (ip (hvec X) (hvec (S.gapFixed X))).re at h
  rwa [gap_nsq_vec, gap_ip_vec] at h

lemma gapFixed_trace_swap (X : M) :
    hs (S.gapFixed X) = ((S.gapFixed X)ᴴ * X).trace.re := by
  have h := congrArg Complex.re (trace_conjTranspose (Xᴴ * S.gapFixed X))
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_re] at h
  exact (S.gapFixed_trace X).trans h.symm

lemma gapDefect_eq (X : M) :
    (ip (hvec X) ((1 - S.gapE) *ᵥ hvec X)).re = hs X - hs (S.gapFixed X) := by
  rw [sub_mulVec, one_mulVec, ip, dotProduct_sub, Complex.sub_re, ← ip, ← ip, ← nsq_eq,
    Complex.ofReal_re, gap_nsq_vec]
  change hs X - (ip (hvec X) (hvec (S.gapFixed X))).re = _
  rw [gap_ip_vec, ← S.gapFixed_trace]

/-- The squared mass lost by fixed-point projection is at most A times the energy. -/
theorem gapFixed_defect [Nonempty d] {A ε : ℝ} (hR : S.Rob A ε 0) (X : M) :
    hs X - hs (S.gapFixed X) ≤ A * (Fintype.card d * S.energy (fun _ : Unit => X)) := by
  have h := re_qf_nonneg (S.gap_operator_bound hR) (hvec X)
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.re_ofReal_mul] at h
  change 0 ≤ A * (ip (hvec X) (S.gapL *ᵥ hvec X)).re -
    (ip (hvec X) ((1 - S.gapE) *ᵥ hvec X)).re at h
  rwa [S.gapDefect_eq, ← S.gap_energy_vec, sub_nonneg] at h

/-- The independent-pair commutator bound limits the mean energy of the observables. -/
lemma gap_average_B_energy {A ε : ℝ} (hR : S.Rob A ε 0) :
    ∑ i, S.ν i * S.energy (fun _ : Unit => S.B i) ≤ ε / 4 := by
  unfold energy lhs
  simp only [Fintype.sum_unique]
  have h (i j : ι) : hs (S.B j * S.B i - S.B i * S.B j) =
      hs (S.B i * S.B j - S.B j * S.B i) := by
    rw [← hs_neg (S.B i * S.B j - S.B j * S.B i), neg_sub]
  calc
    _ = (1 / 4 : ℝ) * ∑ i, ∑ j, S.ν i * S.ν j *
        (hs (S.B i * S.B j - S.B j * S.B i) / Fintype.card d) := by
      simp only [h, Finset.mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ ≤ _ := by linarith only [hR.comm]

/-- The fixed images retain at least the sharp squared mass of the paper. -/
theorem gapFixed_average_B_mass [Nonempty d] {A ε : ℝ} (hA : 1 ≤ A)
    (hR : S.Rob A ε 0) :
    1 - A * ε / 4 ≤ ∑ i, S.ν i * (hs (S.gapFixed (S.B i)) / Fintype.card d) := by
  classical
  have hd : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  have hi (i : ι) : 1 - A * S.energy (fun _ : Unit => S.B i) ≤
      hs (S.gapFixed (S.B i)) / Fintype.card d := by
    apply (le_div_iff₀ hd).mpr
    have h := S.gapFixed_defect hR (S.B i)
    rw [S.hs_B] at h
    linarith only [h]
  calc
    _ ≤ 1 - A * ∑ i, S.ν i * S.energy (fun _ : Unit => S.B i) := by
      have h := mul_le_mul_of_nonneg_left (S.gap_average_B_energy hR) (by linarith : 0 ≤ A)
      linarith only [h]
    _ = ∑ i, S.ν i * (1 - A * S.energy (fun _ : Unit => S.B i)) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, S.ν_sum, Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (S.ν_nonneg i)

/-- For the common eigenbasis, entries of zero sampling weight may be set to zero. -/
noncomputable def gapCentral (i : ι) : M := if 0 < S.ν i then S.gapFixed (S.B i) else 0

lemma gapCentral_herm [Nonempty d] (i : ι) : (S.gapCentral i).IsHermitian := by
  unfold gapCentral
  split_ifs
  · exact S.gapFixed_isHermitian (S.B_herm i)
  · exact isHermitian_zero

lemma gapCentral_commute [Nonempty d] (i j : ι) : Commute (S.gapCentral i) (S.gapCentral j) := by
  unfold gapCentral
  split_ifs with hi hj hj
  · exact S.gapFixed_B_commute hi
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

lemma gapCentral_bounds [Nonempty d] (i : ι) :
    (1 - S.gapCentral i).PosSemidef ∧ (1 + S.gapCentral i).PosSemidef := by
  classical
  by_cases hi : 0 < S.ν i
  · rw [gapCentral, ite_eq_left hi]
    have hminus := (S.Pj_psd i false).smul (by norm_num : (0 : ℂ) ≤ 2)
    have hplus := (S.Pj_psd i true).smul (by norm_num : (0 : ℂ) ≤ 2)
    have h0 : (1 - S.B i).PosSemidef := by
      norm_num [Pj, sgn, smul_smul, sub_eq_add_neg] at hminus
      exact hminus
    have h1 : (1 + S.B i).PosSemidef := by
      norm_num [Pj, sgn, smul_smul] at hplus
      exact hplus
    exact ⟨S.gapFixed_one_sub_psd h0, S.gapFixed_one_add_psd h1⟩
  · simp only [gapCentral, hi, ite_false, sub_zero, add_zero, PosSemidef.one, and_self]

lemma gapCentral_trace (i : ι) :
    hs (S.gapCentral i) = ((S.gapCentral i)ᴴ * S.B i).trace.re := by
  unfold gapCentral
  split_ifs
  · exact S.gapFixed_trace_swap _
  · simp [hs]

lemma gapCentral_mass [Nonempty d] {A ε : ℝ} (hA : 1 ≤ A) (hR : S.Rob A ε 0) :
    1 - A * ε / 4 ≤ ∑ i, S.ν i * (hs (S.gapCentral i) / Fintype.card d) := by
  refine (S.gapFixed_average_B_mass hA hR).trans_eq (sum_congr rfl fun i _ => ?_)
  by_cases hi : 0 < S.ν i
  · simp only [gapCentral, hi, ite_true]
  · have h := (le_of_not_gt hi).antisymm (S.ν_nonneg i)
    simp only [h, zero_mul]

end Papers.LowTotalDegree.Joint.Setup
