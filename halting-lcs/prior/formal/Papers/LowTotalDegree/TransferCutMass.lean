module

public import Papers.LowTotalDegree.TransferEnergy
import Mathlib.Tactic

/-! The trace defect of the cut transfer is exactly the energy of the cut identity. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.Setup

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

variable {n d ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype d] [DecidableEq d]
  [Nonempty d] [Fintype ι]
variable (S : Setup d ι) (V : Matrix d n ℂ)

local notation "CM" => Matrix (n × n) (n × n) ℂ
local notation "EUnit" => atomChoi (1 : Matrix n n ℂ)
local notation "TMap" => averageCheckMap (fun j : ι × Bool => S.ν (Prod.fst j)) (S.cutProjection V)

/-- The scalar cut parameter, expressed directly via the ambient identity projection. -/
noncomputable def betaCut : ℝ :=
  (Fintype.card d : ℝ) * S.energy (fun _ : Unit => V * Vᴴ) / Fintype.card n

lemma cutEnergy_unit (hV : Vᴴ * V = 1) :
    S.cutEnergy V EUnit = S.betaCut V := by
  have h := S.cutEnergy_kraus_scaled V hV (fun _ : Unit => (1 : Matrix n n ℂ))
  have he : choi (fun _ : Unit => (1 : Matrix n n ℂ)) = EUnit := by
    simp only [choi, Fintype.sum_unique, atomChoi]; rfl
  simp only [he, cutEmbed, Matrix.mul_one] at h
  have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold betaCut
  apply (eq_div_iff hn).mpr
  rwa [mul_comm]

lemma cutCorr_unit (hV : Vᴴ * V = 1) :
    S.cutCorr V EUnit = 1 - 2 * S.betaCut V := by
  have hm : mass EUnit = 1 := by
    unfold mass atomChoi
    rw [ofChoi_vec, Matrix.one_mul, conjTranspose_one, Matrix.one_mul, trace_one,
      Complex.natCast_re]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  have he := S.cutEnergy_unit V hV
  unfold cutEnergy at he
  linarith

lemma cutProjection_eq (hV : Vᴴ * V = 1) (i : ι) (f : Bool) :
    S.cutProjection V (i, f) = (1 / 2 : ℂ) • (1 + (sgn f : ℂ) • S.cutObservable V i) := by
  unfold cutProjection Pj cutObservable
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV]

lemma sum_cutProjection_mul_self (hV : Vᴴ * V = 1) (i : ι) :
    ∑ f, S.cutProjection V (i, f) * S.cutProjection V (i, f) =
      (1 / 2 : ℂ) • (1 + S.cutObservable V i * S.cutObservable V i) := by
  simp only [Fintype.sum_bool, S.cutProjection_eq V hV, sgn, ite_true, Bool.false_eq_true,
    ite_false, Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.one_mul, smul_smul]
  module

/-- The one-step defect equals beta; combining this with the power bound gives (1-m(T)≤rβ). -/
theorem transfer_mass_eq_one_sub_beta (hV : Vᴴ * V = 1) :
    mass TMap = 1 - S.betaCut V := by
  have hZ (i : ι × Bool) : (S.cutProjection V i).IsHermitian :=
    (S.cutProjection_psd V i).isHermitian
  have hT : ofChoi TMap 1 = (1 / 2 : ℂ) •
      (1 + ∑ i, (S.ν i : ℂ) • (S.cutObservable V i * S.cutObservable V i)) := by
    rw [ofChoi_averageCheckMap _ hZ, Fintype.sum_prod_type]
    have hcomm (i : ι) (X : Matrix n n ℂ) :
        (S.ν i : ℂ) • ((1 / 2 : ℂ) • X) = (1 / 2 : ℂ) • ((S.ν i : ℂ) • X) :=
      smul_comm _ _ _
    simp only [Matrix.mul_one, ← Finset.smul_sum, S.sum_cutProjection_mul_self V hV,
      hcomm, smul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, S.ν_sum, Complex.ofReal_one, one_smul]
  have hCorr : S.cutCorr V EUnit =
      (∑ i, S.ν i * ((S.cutObservable V i) * S.cutObservable V i).trace.re) / Fintype.card n := by
    simp only [cutCorr, atomChoi, ofChoi_vec, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mass
  rw [hT, trace_smul, trace_add, trace_one, trace_sum]
  have hh := S.cutCorr_unit V hV
  rw [hCorr] at hh
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  simp only [smul_eq_mul, trace_smul, Complex.re_ofReal_mul, Complex.add_re,
    Complex.re_sum, Complex.natCast_re]
  rw [mul_div_assoc, add_div, div_self hn, hh]
  ring

end Papers.LowTotalDegree.Joint.Setup
