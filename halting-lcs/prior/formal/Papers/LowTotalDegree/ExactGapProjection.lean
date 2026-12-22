module

public import Papers.LowTotalDegree.TransferContraction
public import Papers.LowTotalDegree.SpectralCut
import Mathlib.Tactic

/-!
# The spectral gap at zero slack

The averaged sign check on operator Hilbert space is a positive contraction. At zero slack,
each nonzero eigenvalue of its complementary generator is at least `1/A`. It suffices to test
the robustness inequality on the Hilbert–Schmidt unit eigenvectors: these are contractions
when reshaped into matrices.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

local notation "M" => Matrix d d ℂ
local notation "CM" => Matrix (d × d) (d × d) ℂ

omit [DecidableEq d] in
/-- The vectorized trace pairing is the Hilbert–Schmidt pairing. -/
lemma gap_ip_vec (X Y : M) : ip (hvec X) (hvec Y) = (Xᴴ * Y).trace := by
  simp only [ip, dotProduct, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
    hvec, Pi.star_apply, Matrix.mul_apply, conjTranspose_apply]
  exact Finset.sum_comm

omit [DecidableEq d] in
lemma gap_nsq_vec (X : M) : nsq (hvec X) = hs X := by
  simp only [nsq, hvec, hs, Fintype.sum_prod_type]

/-- A Hilbert–Schmidt unit matrix is an admissible one-element list. -/
lemma gap_adm_of_hs_le (X : M) (hX : hs X ≤ 1) : Setup.Adm (fun _ : Unit => X) := by
  have h (Y : M) (hY : Y.PosSemidef) (ht : Y.trace.re ≤ 1) : (1 - Y).PosSemidef := by
    refine psd_of_re_nonneg (isHermitian_one.sub hY.isHermitian) fun v => ?_
    have hq := (qf_le_trace hY v).trans
      ((mul_le_mul_of_nonneg_left ht (nsq_nonneg v)).trans_eq (mul_one _))
    rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, ← Setup.nsq_eq_re]
    exact sub_nonneg.2 hq
  constructor
  · simp only [Fintype.sum_unique]
    exact h _ (posSemidef_conjTranspose_mul_self X) (by rwa [← hs_eq_trace_re])
  · simp only [Fintype.sum_unique]
    exact h _ (posSemidef_self_mul_conjTranspose X) (by rwa [← hs_eq_trace_re'])

namespace Setup

variable (S : Setup d ι)

local notation "wGap" => (fun j : ι × Bool => S.ν (Prod.fst j))
local notation "zGap" => (fun j : ι × Bool => S.Pj (Prod.fst j) (Prod.snd j))

/-- The matrix of the one-check operator on Hilbert–Schmidt space. -/
noncomputable def gapJ : CM := transferMatrix wGap zGap

/-- The complementary spectral generator on Hilbert–Schmidt space. -/
noncomputable def gapL : CM := 1 - S.gapJ

lemma gapJ_psd : S.gapJ.PosSemidef := by
  classical
  exact transferMatrix_psd (w := wGap) (Z := zGap) (fun j => S.ν_nonneg j.1)
    (fun j => S.Pj_psd j.1 j.2)

lemma gapL_psd : S.gapL.PosSemidef := by
  classical
  apply transferMatrix_sub_one_psd (w := wGap) (Z := zGap) (fun j => S.ν_nonneg j.1)
    (fun j => S.Pj_psd j.1 j.2)
  · intro j
    rw [S.one_sub_Pj]
    exact S.Pj_psd _ _
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.smul_sum, S.sum_Pj]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, S.ν_sum, Complex.ofReal_one, one_smul]

lemma gapJ_vec [Nonempty d] (X : M) :
    S.gapJ *ᵥ hvec X = hvec (X - S.L X) := by
  classical
  have hZ (j : ι × Bool) : (zGap j).IsHermitian := (S.Pj_psd j.1 j.2).isHermitian
  rw [gapJ, transferMatrix_vec (w := wGap) hZ, ofChoi_averageCheckMap wGap hZ]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.smul_sum, S.sum_nu_Pj_conj]

lemma gapL_vec [Nonempty d] (X : M) : S.gapL *ᵥ hvec X = hvec (S.L X) := by
  rw [gapL, sub_mulVec, one_mulVec, S.gapJ_vec]
  ext j
  simp [hvec]

/-- The normalized singleton energy equals the generator quadratic form. -/
lemma gap_energy_vec [Nonempty d] (X : M) :
    Fintype.card d * S.energy (fun _ : Unit => X) = (ip (hvec X) (S.gapL *ᵥ hvec X)).re := by
  have hd : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [S.energy_eq, mul_div_cancel₀ _ hd, S.gapL_vec, gap_ip_vec, Fintype.sum_unique]

/-- The normalized output energy equals the squared Euclidean norm of the generator output. -/
lemma gap_lnorm_vec [Nonempty d] (X : M) :
    Fintype.card d * S.lnormL (fun _ : Unit => X) = nsq (S.gapL *ᵥ hvec X) := by
  have hd : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [lnormL, mul_div_cancel₀ _ hd, S.gapL_vec, gap_nsq_vec, lhs, Fintype.sum_unique]

noncomputable def gapChar (x : ℝ) : ℝ := if x = 0 then 1 else 0

/-- The orthogonal projection onto the zero-generator subspace. -/
noncomputable def gapE : CM := Spec.fc S.gapL_psd.isHermitian gapChar

lemma gapE_herm : S.gapE.IsHermitian := Spec.fc_herm _ _

lemma gapE_sq : S.gapE * S.gapE = S.gapE := by
  unfold gapE
  rw [Spec.fc_mul]
  exact Spec.fc_congr _ fun j => by simp only [gapChar]; split_ifs <;> norm_num

lemma gapL_mul_gapE : S.gapL * S.gapE = 0 := by
  unfold gapE
  have hb :
      S.gapL * Spec.fc S.gapL_psd.isHermitian gapChar =
        Spec.fc S.gapL_psd.isHermitian (fun x => x * gapChar x) := by
    rw [← Spec.fc_mul, Spec.fc_id']
  rw [hb, show Spec.fc S.gapL_psd.isHermitian (fun x => x * gapChar x) =
      Spec.fc S.gapL_psd.isHermitian (fun _ => 0) from Spec.fc_congr _ fun j => by
    simp only [gapChar]; split_ifs <;> simp_all]
  simp [Spec.fc]

lemma gapE_act_id (v : d × d → ℂ) (hv : S.gapL *ᵥ v = 0) :
    S.gapE *ᵥ v = v := by
  let R := Spec.fc S.gapL_psd.isHermitian (fun x => if x = 0 then 0 else x⁻¹)
  have hr : 1 - S.gapE = R * S.gapL := by
    unfold R gapE
    conv_rhs => arg 2; rw [← Spec.fc_id' S.gapL_psd.isHermitian]
    rw [← Spec.fc_one S.gapL_psd.isHermitian, ← Spec.fc_sub, Spec.fc_mul]
    refine Spec.fc_congr _ fun j => ?_
    unfold gapChar
    split_ifs with h
    · simp [h]
    · simp [h]
  have h := congrArg (fun X : CM => X *ᵥ v) hr
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hv, mulVec_zero] at h
  exact (sub_eq_zero.mp h).symm

/-- Every nonzero generator eigenvalue is at least the reciprocal of the robust constant. -/
theorem gap_eigenvalue_bound [Nonempty d] {A ε : ℝ} (hR : S.Rob A ε 0) (j : d × d) :
    let x := Spec.ev S.gapL_psd.isHermitian j
    x = 0 ∨ 1 ≤ A * x := by
  classical
  let v := Spec.e S.gapL_psd.isHermitian j
  let X := unvec v
  let x := Spec.ev S.gapL_psd.isHermitian j
  have hn : nsq v = 1 := nsq_e _ _
  have hX : hs X = 1 := by
    rw [← gap_nsq_vec, show hvec X = v from rfl, hn]
  have hr := Rob.all S hR (fun _ : Unit => X) (gap_adm_of_hs_le X hX.le)
  rw [add_zero] at hr
  have hd : 0 ≤ (Fintype.card d : ℝ) := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_left hr hd
  rw [mul_left_comm (Fintype.card d : ℝ) A, S.gap_energy_vec, S.gap_lnorm_vec] at hh
  change (ip v (S.gapL *ᵥ v)).re ≤ A * nsq (S.gapL *ᵥ v) at hh
  have he : S.gapL *ᵥ v = (x : ℂ) • v := Spec.mulVec_e _ _
  have hi : ip v v = 1 := by rw [← nsq_eq, hn, Complex.ofReal_one]
  rw [he, ip, dotProduct_smul, ← ip, hi, smul_eq_mul, mul_one, Complex.ofReal_re] at hh
  have hnsq : nsq ((x : ℂ) • v) = x ^ 2 := by
    unfold nsq
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum,
      Complex.normSq_ofReal]
    change x * x * nsq v = x ^ 2
    rw [hn, mul_one, pow_two]
  rw [hnsq] at hh
  by_cases hx : x = 0
  · exact Or.inl hx
  · have hp : 0 < x := (Spec.ev_nonneg _ S.gapL_psd j).lt_of_ne (Ne.symm hx)
    right
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [hh]

/-- The gap controls the complement of the zero-mode projection in positive order. -/
theorem gap_operator_bound [Nonempty d] {A ε : ℝ} (hR : S.Rob A ε 0) :
    ((A : ℂ) • S.gapL - (1 - S.gapE)).PosSemidef := by
  let H := S.gapL_psd.isHermitian
  have h : ((A : ℂ) • S.gapL - (1 - S.gapE)) =
      Spec.fc H (fun x => A * x - (1 - gapChar x)) := by
    rw [Spec.fc_sub, Spec.fc_smul, Spec.fc_id', Spec.fc_sub, Spec.fc_one]
    rfl
  rw [h]
  refine Spec.fc_psd H fun j => ?_
  rcases S.gap_eigenvalue_bound hR j with h0 | h1
  · simp [gapChar, h0]
  · by_cases h0 : Spec.ev H j = 0
    · simp [gapChar, h0]
    · simp only [gapChar, h0, ite_false, sub_zero]
      exact sub_nonneg.2 h1

end Setup

end Papers.LowTotalDegree.Joint
