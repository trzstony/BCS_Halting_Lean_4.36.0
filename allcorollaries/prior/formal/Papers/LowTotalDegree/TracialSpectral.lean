module

public import Papers.LowTotalDegree.Dilation
public import Papers.LowTotalDegree.JointBasic
public import Papers.LowTotalDegree.Subspace
public import Papers.LowTotalDegree.Sampling
public import Papers.LowTotalDegree.TensorBookkeeping
import Mathlib.Tactic

/-!
# Tracial spectral comparison

Operator-level comparison of conjugated lists along a block dilation and along the corresponding
observables on the original Hilbert space, as used in Lemma 4.1 of `tensor-stability`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.TracialSpectral

open Matrix Finset Real
open scoped MatrixOrder ComplexOrder

variable {d m κ J ι : Type*}
  [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [Fintype κ]

/-- The unnormalized real Hilbert–Schmidt pairing of lists. -/
noncomputable def listPair {n : Type*} [Fintype n] (W Z : κ → Matrix n n ℂ) : ℝ :=
  (∑ a, ((W a)ᴴ * Z a).trace).re

/-- Conjugation of each list entry, allowing an isometric embedding. -/
def conjList {p q : Type*} [Fintype p] [Fintype q] (V : Matrix p q ℂ) (W : κ → Matrix q q ℂ) :
    κ → Matrix p p ℂ := fun a => V * W a * Vᴴ

/-- The unnormalized list form of conjugation by a single matrix. -/
noncomputable def conjForm {p : Type*} [Fintype p] (W : κ → Matrix p p ℂ) (U : Matrix p p ℂ) :
    ℝ := listPair W (conjList U W)

lemma listPair_sub_right {n : Type*} [Fintype n] (W Y Z : κ → Matrix n n ℂ) :
    listPair W (Y - Z) = listPair W Y - listPair W Z := by
  simp only [listPair, Pi.sub_apply, Matrix.mul_sub, trace_sub, sum_sub_distrib, Complex.sub_re]

lemma listPair_self {n : Type*} [Fintype n] (W : κ → Matrix n n ℂ) :
    listPair W W = Joint.lhs W := by
  simp only [listPair, Joint.lhs, Joint.hs_eq_trace_re, Complex.re_sum]

omit [DecidableEq d] [DecidableEq m] [Fintype κ] in
lemma conjList_comp {V : Matrix m d ℂ} (U : Matrix m m ℂ) (W : κ → Matrix d d ℂ) :
    conjList U (conjList V W) = conjList (U * V) W := by
  funext a
  simp only [conjList, conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq d] [DecidableEq m] [Fintype κ] in
lemma conjList_comp_right {V : Matrix m d ℂ} (U : Matrix d d ℂ) (W : κ → Matrix d d ℂ) :
    conjList V (conjList U W) = conjList (V * U) W := by
  funext a
  simp only [conjList, conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq m] in
lemma listPair_lift {V : Matrix m d ℂ} (hV : Vᴴ * V = 1) (W Z : κ → Matrix d d ℂ) :
    listPair (conjList V W) (conjList V Z) = listPair W Z := by
  unfold listPair
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [conjList, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [show V * ((W a)ᴴ * Vᴴ) * (V * Z a * Vᴴ) =
    V * ((W a)ᴴ * (Vᴴ * V) * Z a * Vᴴ) by simp only [Matrix.mul_assoc],
    hV, Matrix.mul_one, trace_mul_comm V, Matrix.mul_assoc, hV, Matrix.mul_one]

omit [DecidableEq m] in
lemma lhs_lift {V : Matrix m d ℂ} (hV : Vᴴ * V = 1) (W : κ → Matrix d d ℂ) :
    Joint.lhs (conjList V W) = Joint.lhs W := by
  rw [← listPair_self, ← listPair_self, listPair_lift hV]

omit [DecidableEq d] [DecidableEq m] in
private lemma hs_eq_dilation_norm_sq {p q : Type*} [Fintype p] [Fintype q] (Z : Matrix p q ℂ) :
    Joint.hs Z = ‖Dilation.hs Z‖ ^ 2 := by
  rw [Joint.hs_eq_trace_re, Dilation.hs_norm_sq]

omit [DecidableEq m] in
lemma lhs_le_card (W : κ → Matrix d d ℂ) (hW : Joint.Setup.Adm W) :
    Joint.lhs W ≤ Fintype.card d := by
  have hp := hW.1.trace_nonneg
  have h := (Complex.nonneg_iff.mp hp).1
  simp only [trace_sub, trace_one, Complex.sub_re, trace_sum, Complex.re_sum,
    Complex.natCast_re, ← Joint.hs_eq_trace_re] at h
  exact sub_nonneg.mp h

/-- Comparing one pair of conjugations costs at most twice the Hilbert–Schmidt displacement
times the norm of the admissible list. Both conjugating maps may be products of involutions. -/
theorem conjugation_form_comparison {V : Matrix m d ℂ} (hV : Vᴴ * V = 1)
    {R : Matrix m m ℂ} {H : Matrix d d ℂ} (hR : Rᴴ * R = 1) (hH : Hᴴ * H = 1)
    (W : κ → Matrix d d ℂ) (hW : Joint.Setup.Adm W) :
    |conjForm (conjList V W) R - conjForm W H| ≤
      2 * √(Fintype.card d : ℝ) * ‖Dilation.hs (R * V - V * H)‖ := by
  let Z := R * V - V * H
  let P : κ → Matrix m m ℂ := fun a => Z * W a * (R * V)ᴴ
  let Q : κ → Matrix m m ℂ := fun a => (V * H) * W a * Zᴴ
  have hRV : (R * V)ᴴ * (R * V) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ, hR, Matrix.one_mul, hV]
  have hVH : (V * H)ᴴ * (V * H) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hH]
  have hP : Joint.lhs P ≤ ‖Dilation.hs Z‖ ^ 2 := by
    simp only [Joint.lhs, P, hs_eq_dilation_norm_sq]
    exact Dilation.list_left hRV (sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hW.2))
  have hQ : Joint.lhs Q ≤ ‖Dilation.hs Z‖ ^ 2 := by
    simp only [Joint.lhs, Q, hs_eq_dilation_norm_sq]
    exact Dilation.list_right hVH (sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hW.1))
  have hdiff : conjList (R * V) W - conjList (V * H) W = P + Q := by
    funext a
    exact Dilation.conj_diff R H (W a)
  have hq : conjForm (conjList V W) R - conjForm W H = listPair (conjList V W) (P + Q) := by
    simp only [conjForm, ← listPair_lift hV W (conjList H W), conjList_comp, conjList_comp_right,
      ← listPair_sub_right, hdiff]
  rw [hq]
  calc
    |listPair (conjList V W) (P + Q)| ≤ √(Joint.lhs (conjList V W)) * √(Joint.lhs (P + Q)) :=
      Joint.abs_re_inner_le _ _
    _ ≤ √(Fintype.card d : ℝ) * (√(Joint.lhs P) + √(Joint.lhs Q)) := by
      exact mul_le_mul (sqrt_le_sqrt ((lhs_lift hV W).trans_le (lhs_le_card W hW)))
        (Joint.sqrt_lhs_add_le _ _) (sqrt_nonneg _) (sqrt_nonneg _)
    _ ≤ √(Fintype.card d : ℝ) * (‖Dilation.hs Z‖ + ‖Dilation.hs Z‖) := by
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      exact add_le_add ((sqrt_le_left (norm_nonneg _)).mpr hP)
        ((sqrt_le_left (norm_nonneg _)).mpr hQ)
    _ = _ := by dsimp only [Z]; ring

omit [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [Fintype κ] in
private lemma weighted_sqrt_le {T : Type*} [Fintype T] (q x : T → ℝ)
    (hq : ∀ t, 0 ≤ q t) (hq1 : ∑ t, q t = 1) (hx : ∀ t, 0 ≤ x t) :
    ∑ t, q t * √(x t) ≤ √(∑ t, q t * x t) := by
  have h := Real.sum_sqrt_mul_sqrt_le univ hq (fun t => mul_nonneg (hq t) (hx t))
  rw [hq1, sqrt_one, one_mul] at h
  refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) h
  rw [sqrt_mul (hq t), ← mul_assoc, mul_self_sqrt (hq t)]

/-- Average of the unnormalized list comparison. For a displacement budget
`E‖RV−VH‖² ≤ 4 t² e D`, the comparison costs at most `4 t √e D`. -/
theorem average_conjugation_form_comparison [Fintype J] (q : J → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hq1 : ∑ j, q j = 1) (V : J → Matrix m d ℂ) (hV : ∀ j, (V j)ᴴ * V j = 1)
    (R : J → Matrix m m ℂ) (H : J → Matrix d d ℂ)
    (hR : ∀ j, (R j)ᴴ * R j = 1) (hH : ∀ j, (H j)ᴴ * H j = 1)
    (W : κ → Matrix d d ℂ) (hW : Joint.Setup.Adm W) {t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e)
    (hbudget : ∑ j, q j * ‖Dilation.hs (R j * V j - V j * H j)‖ ^ 2 ≤
      4 * t ^ 2 * e * Fintype.card d) :
    |(∑ j, q j * conjForm (conjList (V j) W) (R j)) - ∑ j, q j * conjForm W (H j)| ≤
      4 * t * √e * Fintype.card d := by
  let z (j : J) := ‖Dilation.hs (R j * V j - V j * H j)‖
  have hz : ∀ j, 0 ≤ z j := fun _ => norm_nonneg _
  have hsum : ∑ j, q j * z j ≤ √(∑ j, q j * z j ^ 2) := by
    simpa only [sqrt_sq (hz _)] using weighted_sqrt_le q (fun j => z j ^ 2) hq hq1
      (fun _ => sq_nonneg _)
  have hs := sqrt_le_sqrt hbudget
  have hroot : √(4 * t ^ 2 * e * Fintype.card d) = 2 * t * √e * √(Fintype.card d : ℝ) := by
    rw [sqrt_mul (by positivity : 0 ≤ 4 * t ^ 2 * e), sqrt_mul (by positivity : 0 ≤ 4 * t ^ 2),
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_sq ht, show √(4 : ℝ) = 2 by norm_num]
  have hD : 0 ≤ (Fintype.card d : ℝ) := Nat.cast_nonneg _
  simp only [← sum_sub_distrib, ← mul_sub]
  calc
    |∑ j, q j * (conjForm (conjList (V j) W) (R j) - conjForm W (H j))| ≤
        ∑ j, q j * |conjForm (conjList (V j) W) (R j) - conjForm W (H j)| := by
      apply (abs_sum_le_sum_abs _ _).trans_eq
      exact sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hq j)]
    _ ≤ ∑ j, q j * (2 * √(Fintype.card d : ℝ) * z j) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (conjugation_form_comparison (hV j) (hR j) (hH j) W hW) (hq j)
    _ = 2 * √(Fintype.card d : ℝ) * ∑ j, q j * z j := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ 2 * √(Fintype.card d : ℝ) * (2 * t * √e * √(Fintype.card d : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← hroot]
      exact hsum.trans hs
    _ = _ := by
      calc
        _ = (4 * t * √e) * (√(Fintype.card d : ℝ) * √(Fintype.card d : ℝ)) := by ring
        _ = _ := by rw [mul_self_sqrt hD]

section Averaging

variable [Fintype ι] (S : Joint.Setup d ι)

omit [DecidableEq d] in
private lemma listPair_weighted_sum (W : κ → Matrix d d ℂ)
    (Z : ι → κ → Matrix d d ℂ) (p : ι → ℝ) :
    listPair W (fun a => ∑ i, (p i : ℂ) • Z i a) = ∑ i, p i * listPair W (Z i) := by
  simp only [listPair, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
    Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma listPair_U (W : κ → Matrix d d ℂ) :
    listPair W (fun a => S.U (W a)) = ∑ i, S.ν i * conjForm W (S.B i) := by
  simp only [S.U_apply, listPair_weighted_sum, conjForm]
  exact sum_congr rfl fun i _ => by
    have hc : conjList (S.B i) W = (fun a => S.B i * W a * S.B i) := by
      funext a
      unfold conjList
      rw [S.Bstar]
    rw [hc]

lemma listPair_UU (W : κ → Matrix d d ℂ) :
    listPair W (fun a => S.U (S.U (W a))) =
      ∑ i, ∑ j, S.ν i * S.ν j * conjForm W (S.B i * S.B j) := by
  simp only [S.U_apply, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    listPair_weighted_sum, Finset.mul_sum, mul_assoc, conjForm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hc : conjList (S.B i * S.B j) W =
      (fun a => S.B i * (S.B j * (W a * (S.B j * S.B i)))) := by
    funext a
    unfold conjList
    simp only [conjTranspose_mul, S.Bstar, Matrix.mul_assoc]
  rw [hc]

private lemma U_eq_self_sub_L (Z : Matrix d d ℂ) : S.U Z = Z - (2 : ℂ) • S.L Z := by
  rw [S.L_apply]
  module

private lemma UU_eq_self_sub_L (Z : Matrix d d ℂ) :
    S.U (S.U Z) = Z - (4 : ℂ) • S.L Z + (4 : ℂ) • S.L (S.L Z) := by
  calc
    S.U (S.U Z) = S.U Z - (2 : ℂ) • S.U (S.L Z) := by
      rw [← map_smul, ← map_sub, ← U_eq_self_sub_L]
    _ = _ := by
      rw [U_eq_self_sub_L S Z, U_eq_self_sub_L S (S.L Z)]
      module

variable [Nonempty d]

/-- The operator list estimate from the bound for the difference of the first and second
conjugation moments. The normalization is with respect to the input dimension. -/
theorem list_bound_from_moment_gap (W : κ → Matrix d d ℂ) {χ e : ℝ} (hχ : χ ≤ 1 / 2)
    (hgap : (∑ i, S.ν i * conjForm W (S.B i)) -
      (∑ i, ∑ j, S.ν i * S.ν j * conjForm W (S.B i * S.B j)) -
      χ * (Joint.lhs W - ∑ i, S.ν i * conjForm W (S.B i)) ≤
      (4 * (1 + χ) + 8) * √e * Fintype.card d) :
    S.energy W ≤ 4 * S.lnormL W + 16 * √e := by
  classical
  let D : ℝ := Fintype.card d
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have hU : listPair W (fun a => S.U (W a)) / D =
      Joint.lhs W / D - 2 * S.energy W := by
    simp only [listPair, Complex.re_sum, U_eq_self_sub_L, Matrix.mul_sub, Matrix.mul_smul,
      trace_sub, trace_smul, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, sum_sub_distrib, ← Finset.mul_sum]
    rw [S.energy_eq]
    simp only [D, Joint.lhs, Joint.hs_eq_trace_re]
    ring
  have hUU : listPair W (fun a => S.U (S.U (W a))) / D =
      Joint.lhs W / D - 4 * S.energy W + 4 * S.lnormL W := by
    simp only [listPair, Complex.re_sum, UU_eq_self_sub_L, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_smul, trace_sub, trace_add, trace_smul, Complex.sub_re, Complex.add_re,
      smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, S.trace_L_adj (W _) (S.L (W _))]
    rw [S.energy_eq, Joint.Setup.lnormL]
    simp only [D, Joint.lhs, Joint.hs_eq_trace_re]
    ring
  have hgap' := (div_le_div_iff_of_pos_right hD).mpr hgap
  change _ ≤ (4 * (1 + χ) + 8) * √e * D / D at hgap'
  rw [mul_div_cancel_right₀ _ hD.ne', sub_div, sub_div, mul_div_assoc, sub_div,
    ← listPair_U, ← listPair_UU] at hgap'
  exact Tensor.spec_list_bound hχ (S.energy_nonneg W) hU hUU hgap'

end Averaging

section Composition

variable [Fintype ι] [Fintype J] (S : Joint.Setup d ι)

/-- Under any finite coupling whose observable indices are independent, the local dilation
moment bound transfers to the actual observables of the tracial strategy. -/
theorem moment_gap_of_joint_dilation
    (q : J → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (i₁ i₂ : J → ι) (hind : ∀ f : ι → ι → ℝ,
      ∑ j, q j * f (i₁ j) (i₂ j) = ∑ i, ∑ j, S.ν i * S.ν j * f i j)
    (V : J → Matrix m d ℂ) (hV : ∀ j, (V j)ᴴ * V j = 1)
    (R₁ R₂ : J → Matrix m m ℂ)
    (hR₁ : ∀ j, (R₁ j)ᴴ * R₁ j = 1) (hR₂ : ∀ j, (R₂ j)ᴴ * R₂ j = 1)
    (W : κ → Matrix d d ℂ) (hW : Joint.Setup.Adm W) {χ e : ℝ} (hχ : 0 ≤ χ) (he : 0 ≤ e)
    (h₁ : ∑ j, q j * ‖Dilation.hs (R₁ j * V j - V j * S.B (i₁ j))‖ ^ 2 ≤
      4 * e * Fintype.card d)
    (h₂ : ∑ j, q j * ‖Dilation.hs (R₂ j * V j - V j * S.B (i₂ j))‖ ^ 2 ≤
      4 * e * Fintype.card d)
    (hlocal : (∑ j, q j * conjForm (conjList (V j) W) (R₁ j)) -
      (∑ j, q j * conjForm (conjList (V j) W) (R₁ j * R₂ j)) ≤
      χ * (Joint.lhs W - ∑ j, q j * conjForm (conjList (V j) W) (R₁ j))) :
    (∑ i, S.ν i * conjForm W (S.B i)) -
      (∑ i, ∑ j, S.ν i * S.ν j * conjForm W (S.B i * S.B j)) -
      χ * (Joint.lhs W - ∑ i, S.ν i * conjForm W (S.B i)) ≤
      (4 * (1 + χ) + 8) * √e * Fintype.card d := by
  let H₁ (j : J) := S.B (i₁ j)
  let H₂ (j : J) := S.B (i₂ j)
  have hH₁ (j : J) : (H₁ j)ᴴ = H₁ j ∧ H₁ j * H₁ j = 1 :=
    ⟨S.Bstar (i₁ j), S.B_sq (i₁ j)⟩
  have hH₂ (j : J) : (H₂ j)ᴴ = H₂ j ∧ H₂ j * H₂ j = 1 :=
    ⟨S.Bstar (i₂ j), S.B_sq (i₂ j)⟩
  have hB₁ (j : J) : (H₁ j)ᴴ * H₁ j = 1 := by rw [(hH₁ j).1, (hH₁ j).2]
  have hB₂ (j : J) : (H₂ j)ᴴ * H₂ j = 1 := by rw [(hH₂ j).1, (hH₂ j).2]
  have hm₁ : ∑ j, q j * conjForm W (H₁ j) = ∑ i, S.ν i * conjForm W (S.B i) := by
    rw [hind (fun i _ => conjForm W (S.B i))]
    exact sum_congr rfl fun i _ => by
      rw [show (∑ j, S.ν i * S.ν j * conjForm W (S.B i)) =
        (S.ν i * conjForm W (S.B i)) * ∑ j, S.ν j by
          rw [Finset.mul_sum]; exact sum_congr rfl fun j _ => by ring, S.ν_sum, mul_one]
  have hm₂ : ∑ j, q j * conjForm W (H₁ j * H₂ j) =
      ∑ i, ∑ j, S.ν i * S.ν j * conjForm W (S.B i * S.B j) :=
    hind (fun i j => conjForm W (S.B i * S.B j))
  have ha := average_conjugation_form_comparison q hq hq1 V hV R₁ H₁ hR₁ hB₁ W hW
    (t := 1) (by positivity) he (by simpa only [one_pow, mul_one] using h₁)
  simp only [hm₁, mul_one] at ha
  let R (j : J) := R₁ j * R₂ j
  let H (j : J) := H₁ j * H₂ j
  have hR (j : J) : (R j)ᴴ * R j = 1 := by
    dsimp only [R]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R₁ j)ᴴ, hR₁, Matrix.one_mul, hR₂]
  have hH (j : J) : (H j)ᴴ * H j = 1 := by
    dsimp only [H]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (H₁ j)ᴴ, hB₁, Matrix.one_mul, hB₂]
  have hbudget : ∑ j, q j * ‖Dilation.hs (R j * V j - V j * H j)‖ ^ 2 ≤
      4 * 2 ^ 2 * e * Fintype.card d := by
    have hp (j : J) : ‖Dilation.hs (R j * V j - V j * H j)‖ ^ 2 ≤
        2 * (‖Dilation.hs (R₁ j * V j - V j * H₁ j)‖ ^ 2 +
          ‖Dilation.hs (R₂ j * V j - V j * H₂ j)‖ ^ 2) := by
      have hH₂' : H₂ j * (H₂ j)ᴴ = 1 := by rw [(hH₂ j).1, (hH₂ j).2]
      have := Dilation.telescope (V := V j) (hR₁ j) hH₂' (R₂ := R₂ j) (H₁ := H₁ j)
      have h := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith [sq_nonneg (‖Dilation.hs (R₁ j * V j - V j * H₁ j)‖ -
        ‖Dilation.hs (R₂ j * V j - V j * H₂ j)‖)]
    calc
      _ ≤ ∑ j, q j * (2 * (‖Dilation.hs (R₁ j * V j - V j * H₁ j)‖ ^ 2 +
          ‖Dilation.hs (R₂ j * V j - V j * H₂ j)‖ ^ 2)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j) (hq j)
      _ = 2 * ((∑ j, q j * ‖Dilation.hs (R₁ j * V j - V j * H₁ j)‖ ^ 2) +
          ∑ j, q j * ‖Dilation.hs (R₂ j * V j - V j * H₂ j)‖ ^ 2) := by
        rw [← sum_add_distrib, Finset.mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := by linarith
  have hb := average_conjugation_form_comparison q hq hq1 V hV R H hR hH W hW
    (t := 2) (by positivity) he hbudget
  dsimp only [R, H] at hb
  rw [hm₂] at hb
  rcases abs_le.mp ha with ⟨ha₁, ha₂⟩
  rcases abs_le.mp hb with ⟨hb₁, hb₂⟩
  have haχ := mul_le_mul_of_nonneg_left ha₁ hχ
  linarith

end Composition

section ExactCoupling

variable {X T : Type*} [Fintype X] [DecidableEq X] [Fintype T]

/-- The two observable queries have independent signs even at a repeated point. The sampled
block is retained as an auxiliary index so both observables can use the same dilation. -/
abbrev BlockSignPair (X T : Type*) := (X × T) × (X × T) × Finset X

/-- Marginal weight of a uniformly sampled point and a separately sampled sign. -/
noncomputable def signQueryWeight (ρ : T → ℝ) (i : X × T) : ℝ :=
  ρ i.2 / Fintype.card X

/-- Block law, followed by the exact pair sampler and independent signs at both positions. -/
noncomputable def blockSignPairWeight (μ : Finset X → ℝ) (ρ : T → ℝ)
    (j : BlockSignPair X T) : ℝ :=
  (μ j.2.2 * ((if j.1.1 ∈ j.2.2 then (1 : ℝ) else 0) / j.2.2.card) *
    condZ (Fintype.card X) j.2.2 j.1.1 j.2.1.1) * ρ j.1.2 * ρ j.2.1.2

omit [Fintype T] in
lemma blockSignPairWeight_nonneg {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    {ρ : T → ℝ} (hρ : ∀ σ, 0 ≤ ρ σ) (j : BlockSignPair X T) :
    0 ≤ blockSignPairWeight μ ρ j := by
  have hn : (1 : ℝ) ≤ Fintype.card X := by
    exact_mod_cast hμ.two_le_card.trans' (by decide : 1 ≤ 2)
  have hfrac : (0 : ℝ) ≤ 1 - 1 / Fintype.card X := by
    have h0 : (0 : ℝ) < Fintype.card X := by linarith
    linarith [(div_le_one h0).mpr hn]
  by_cases hz : μ j.2.2 = 0
  · simp [blockSignPairWeight, hz]
  have hS := card_sub_one_pos_of_two_le (hμ.two_le_of_ne_zero j.2.2 hz)
  have hcond : 0 ≤ condZ (Fintype.card X) j.2.2 j.1.1 j.2.1.1 := by
    unfold condZ
    positivity
  unfold blockSignPairWeight
  positivity [hμ.nonneg j.2.2, hρ j.1.2, hρ j.2.1.2]

/-- The exact pair law makes the two signed observable queries independent after the block
index is marginalized. -/
theorem blockSignPairWeight_expect {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    (ρ : T → ℝ) (f : (X × T) → (X × T) → ℝ) :
    ∑ j, blockSignPairWeight μ ρ j * f j.1 j.2.1 =
      ∑ i, ∑ j, signQueryWeight ρ i * signQueryWeight ρ j * f i j := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ρ i.2 * ρ j.2 * f i j * sampleProb μ i.1 j.1 := by
      unfold sampleProb
      rw [Finset.mul_sum]
      exact sum_congr rfl fun S _ => by simp only [blockSignPairWeight]; ring
    _ = _ := by
      rw [hμ.sampleProb_eq]
      unfold signQueryWeight
      ring

omit [DecidableEq X] in
lemma sum_signQueryWeight [Nonempty X] (ρ : T → ℝ) (hρ : ∑ t, ρ t = 1) :
    ∑ i : X × T, signQueryWeight ρ i = 1 := by
  simp only [signQueryWeight, Fintype.sum_prod_type, ← Finset.sum_div, hρ, Finset.sum_const,
    card_univ, nsmul_eq_mul]
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma sum_blockSignPairWeight {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    (ρ : T → ℝ) (hρ : ∑ t, ρ t = 1) :
    ∑ j, blockSignPairWeight μ ρ j = 1 := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by have := hμ.two_le_card; omega)
  have h := blockSignPairWeight_expect hμ ρ (fun _ _ => 1)
  simp only [mul_one, ← Finset.mul_sum, sum_signQueryWeight ρ hρ] at h
  simpa only [mul_one] using h

end ExactCoupling

section LocalOverlap

variable {X C : Type*} [Fintype X] [DecidableEq X] [DecidableEq C]

omit [Fintype X] in
lemma condZ_comm_on {n : ℕ} {S : Finset X} {x z : X} (hx : x ∈ S) (hz : z ∈ S) :
    condZ n S x z = condZ n S z x := by
  by_cases h : x = z
  · subst z; rfl
  · simp [condZ, hx, hz, h, Ne.symm h]

omit [Fintype X] in
lemma sum_condZ_in_block {n : ℕ} (hn : 0 < n) {S : Finset X} (hS : 2 ≤ S.card) (x : X)
    (hx : x ∈ S) : ∑ z ∈ S, (1 / (S.card : ℝ)) * condZ n S x z = 1 / (S.card : ℝ) := by
  calc
    _ = ∑ z ∈ S, (1 / (S.card : ℝ)) * condZ n S z x :=
      sum_congr rfl fun z hz => by rw [condZ_comm_on hx hz]
    _ = _ := sum_condZ_eq hn hS hx

omit [Fintype X] in
/-- By exact exchangeability and the local agreement bound, seeing agreement and then disagreement
costs at most `χ` times the probability of disagreement at the first coordinate. -/
theorem local_agreement_moment_gap [Finite X] {n : ℕ} (hn : 0 < n) {S : Finset X} (hS : 2 ≤ S.card)
    (g h : X → C) {χ : ℝ} (hχ : 0 ≤ χ)
    (hag : (∃ x ∈ S, g x ≠ h x) →
      ((S.filter fun x => g x = h x).card : ℝ) ≤ χ * ((S.card : ℝ) - 1)) :
    (∑ x ∈ S, (1 / (S.card : ℝ)) * (if g x = h x then (1 : ℝ) else 0)) -
      (∑ x ∈ S, ∑ z ∈ S, (1 / (S.card : ℝ)) * condZ n S x z *
        (if g x = h x then (1 : ℝ) else 0) * (if g z = h z then (1 : ℝ) else 0)) ≤
      χ * (1 - ∑ x ∈ S, (1 / (S.card : ℝ)) * (if g x = h x then (1 : ℝ) else 0)) := by
  let := Fintype.ofFinite X
  let a (x : X) : ℝ := if g x = h x then 1 else 0
  let p : ℝ := 1 / S.card
  have hp : 0 ≤ p := by positivity
  have hsum (x : X) (hx : x ∈ S) : ∑ z ∈ S, p * condZ n S x z = p :=
    sum_condZ_in_block hn hS x hx
  have hsumP : ∑ _x ∈ S, p = 1 := by
    simp only [sum_const, nsmul_eq_mul, p]
    have hp0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hfact : (∑ x ∈ S, p * a x) - (∑ x ∈ S, ∑ z ∈ S, p * condZ n S x z * a x * a z) =
      ∑ x ∈ S, ∑ z ∈ S, p * condZ n S x z * a x * (1 - a z) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    calc
      p * a x - (∑ z ∈ S, p * condZ n S x z * a x * a z) =
        (∑ z ∈ S, p * condZ n S x z * a x) -
          (∑ z ∈ S, p * condZ n S x z * a x * a z) := by rw [← Finset.sum_mul, hsum x hx]
      _ = _ := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun z _ => by ring
  have hswap :
      (∑ x ∈ S, ∑ z ∈ S, p * condZ n S x z * a x * (1 - a z)) =
      ∑ x ∈ S, p * (1 - a x) * ∑ z ∈ S, condZ n S x z * a z := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [condZ_comm_on hz hx]
    ring
  have hrow (x : X) (hx : x ∈ S) :
      p * (1 - a x) * (∑ z ∈ S, condZ n S x z * a z) ≤ χ * (p * (1 - a x)) := by
    by_cases hxh : g x = h x
    · simp [a, hxh]
    have hcoef : (1 - 1 / (n : ℝ)) * χ ≤ χ := by
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / n) hχ
      nlinarith
    have hrowU : ∑ z, condZ n S x z * a z ≤ (1 - 1 / (n : ℝ)) * χ :=
      agreement_prob_le hn hS hxh (hag ⟨x, hx, hxh⟩)
    have hrestrict : ∑ z ∈ S, condZ n S x z * a z = ∑ z, condZ n S x z * a z :=
      sum_subset (subset_univ _) fun z _ hz => by
        have hzx : z ≠ x := fun e => hz (e.symm ▸ hx)
        simp [condZ, hz, hzx]
    simp only [a, hxh, ite_false, sub_zero, mul_one]
    rw [mul_comm χ p]
    exact mul_le_mul_of_nonneg_left ((le_of_eq hrestrict).trans (hrowU.trans hcoef)) hp
  change (∑ x ∈ S, p * a x) - (∑ x ∈ S, ∑ z ∈ S, p * condZ n S x z * a x * a z) ≤ _
  rw [hfact, hswap]
  calc
    _ ≤ ∑ x ∈ S, χ * (p * (1 - a x)) := sum_le_sum fun x hx => hrow x hx
    _ = _ := by simp only [← Finset.mul_sum, mul_sub, mul_one, sum_sub_distrib, hsumP, p, a]

end LocalOverlap

section Diagonal

/-- The list form of an entrywise map, written in an eigenbasis of the block observables. -/
noncomputable def kernelForm (W : κ → Matrix m m ℂ) (K : m → m → ℝ) : ℝ :=
  ∑ p : κ × m × m, ‖W p.1 p.2.2 p.2.1‖ ^ 2 * K p.2.2 p.2.1

omit [DecidableEq m] in
lemma kernelForm_one (W : κ → Matrix m m ℂ) : kernelForm W (fun _ _ => 1) = Joint.lhs W := by
  simp only [kernelForm, Joint.lhs, Joint.hs, Fintype.sum_prod_type, mul_one,
    Complex.normSq_eq_norm_sq]
  exact sum_congr rfl fun a _ => sum_comm

omit [DecidableEq m] in
lemma kernelForm_sub (W : κ → Matrix m m ℂ) (K L : m → m → ℝ) :
    kernelForm W (fun x y => K x y - L x y) = kernelForm W K - kernelForm W L := by
  simp only [kernelForm, mul_sub, sum_sub_distrib]

omit [DecidableEq m] in
lemma kernelForm_smul (W : κ → Matrix m m ℂ) (K : m → m → ℝ) (c : ℝ) :
    kernelForm W (fun x y => c * K x y) = c * kernelForm W K := by
  simp only [kernelForm, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq m] in
lemma kernelForm_sum {A : Type*} (W : κ → Matrix m m ℂ) (s : Finset A) (q : A → ℝ)
    (K : A → m → m → ℝ) :
    ∑ a ∈ s, q a * kernelForm W (K a) =
      kernelForm W (fun x y => ∑ a ∈ s, q a * K a x y) := by
  simp only [kernelForm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq m] in
lemma kernelForm_sum_unweighted {A : Type*} (W : κ → Matrix m m ℂ) (s : Finset A)
    (K : A → m → m → ℝ) :
    ∑ a ∈ s, kernelForm W (K a) = kernelForm W (fun x y => ∑ a ∈ s, K a x y) := by
  simpa only [one_mul] using kernelForm_sum W s (fun _ => 1) K

omit [DecidableEq m] in
lemma kernelForm_mono (W : κ → Matrix m m ℂ) {K L : m → m → ℝ}
    (h : ∀ x y, K x y ≤ L x y) : kernelForm W K ≤ kernelForm W L :=
  sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p.2.2 p.2.1) (sq_nonneg _)

lemma conjForm_diagonal (W : κ → Matrix m m ℂ) (r : m → ℝ) :
    conjForm W (diagonal fun k => (r k : ℂ)) = kernelForm W (fun k l => r k * r l) := by
  let D := diagonal fun k => (r k : ℂ)
  have hD : Dᴴ = D := by
    dsimp only [D]
    rw [diagonal_conjTranspose]
    congr 1
    exact funext fun k => Complex.conj_ofReal (r k)
  change conjForm W D = _
  simp only [conjForm, listPair, conjList, hD, Complex.re_sum, kernelForm, Fintype.sum_prod_type,
    Matrix.trace, Matrix.diag]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [D, mul_diagonal, diagonal_mul, conjTranspose_apply, Complex.star_def]
  rw [show (starRingEnd ℂ) (W a k j) * ((r k : ℂ) * W a k j * (r j : ℂ)) =
      W a k j * (starRingEnd ℂ) (W a k j) * ((r k * r j : ℝ) : ℂ) by push_cast; ring,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

variable {X C T : Type*} [DecidableEq X] [DecidableEq C] [Fintype T]

/-- The diagonal sign matrices in an outcome basis. -/
noncomputable def blockDiag (tag : m → X → C) (sign : T → C → ℝ) (x : X) (σ : T) :
    Matrix m m ℂ := diagonal fun k => (sign σ (tag k x) : ℂ)

omit [Fintype m] [DecidableEq X] [DecidableEq C] [Fintype T] in
lemma blockDiag_herm (tag : m → X → C) (sign : T → C → ℝ) (x : X) (σ : T) :
    (blockDiag tag sign x σ).IsHermitian := by
  rw [IsHermitian, blockDiag, diagonal_conjTranspose]
  congr 1
  exact funext fun k => Complex.conj_ofReal (sign σ (tag k x))

omit [DecidableEq X] [DecidableEq C] [Fintype T] in
lemma blockDiag_sq (tag : m → X → C) (sign : T → C → ℝ)
    (hsgn : ∀ σ c, sign σ c * sign σ c = 1) (x : X) (σ : T) :
    blockDiag tag sign x σ * blockDiag tag sign x σ = 1 := by
  rw [blockDiag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  rw [← Complex.ofReal_mul, hsgn, Complex.ofReal_one]

omit [DecidableEq X] in
/-- Averaging the single-point sign conjugation multiplies each matrix entry by the agreement
indicator for the two labels. -/
lemma average_single_diag (W : κ → Matrix m m ℂ) (tag : m → X → C)
    (sign : T → C → ℝ) (ρ : T → ℝ)
    (hortho : ∀ c c', ∑ σ, ρ σ * (sign σ c * sign σ c') = if c = c' then 1 else 0) (x : X) :
    ∑ σ, ρ σ * conjForm W (blockDiag tag sign x σ) =
      kernelForm W (fun k l => if tag k x = tag l x then 1 else 0) := by
  simp only [blockDiag, conjForm_diagonal, kernelForm_sum]
  exact congrArg (kernelForm W) (funext fun k => funext fun l => hortho _ _)

omit [DecidableEq X] in
/-- Separate signs at both positions make the product conjugation multiply each entry by the
product of the two agreement indicators. -/
lemma average_double_diag (W : κ → Matrix m m ℂ) (tag : m → X → C)
    (sign : T → C → ℝ) (ρ : T → ℝ)
    (hortho : ∀ c c', ∑ σ, ρ σ * (sign σ c * sign σ c') = if c = c' then 1 else 0)
    (x z : X) :
    ∑ σ, ∑ τ, ρ σ * ρ τ * conjForm W (blockDiag tag sign x σ * blockDiag tag sign z τ) =
      kernelForm W (fun k l => (if tag k x = tag l x then 1 else 0) *
        (if tag k z = tag l z then 1 else 0)) := by
  have hprod (σ τ : T) :
      conjForm W (blockDiag tag sign x σ * blockDiag tag sign z τ) =
        kernelForm W (fun k l => (sign σ (tag k x) * sign σ (tag l x)) *
          (sign τ (tag k z) * sign τ (tag l z))) := by
    rw [blockDiag, blockDiag, diagonal_mul_diagonal]
    simp only [← Complex.ofReal_mul, conjForm_diagonal]
    congr 1
    funext k l
    ring
  simp only [hprod, mul_assoc, ← Finset.mul_sum, kernelForm_sum]
  congr 1
  funext k l
  calc
    _ = (∑ σ, ρ σ * (sign σ (tag k x) * sign σ (tag l x))) *
        (∑ τ, ρ τ * (sign τ (tag k z) * sign τ (tag l z))) := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun σ _ => ?_
      simp only [Finset.mul_sum]
      exact sum_congr rfl fun τ _ => by ring
    _ = _ := by rw [hortho, hortho]

/-- The local diagonal operator gap, before averaging over the block law. -/
theorem local_diagonal_moment_gap [Finite X] {n : ℕ} (hn : 0 < n) (S : Finset X)
    (hS : 2 ≤ S.card) (W : κ → Matrix m m ℂ) (tag : m → X → C)
    (sign : T → C → ℝ) (ρ : T → ℝ)
    (hortho : ∀ c c', ∑ σ, ρ σ * (sign σ c * sign σ c') = if c = c' then 1 else 0)
    {χ : ℝ} (hχ : 0 ≤ χ)
    (hag : ∀ k l, (∃ x ∈ S, tag k x ≠ tag l x) →
      ((S.filter fun x => tag k x = tag l x).card : ℝ) ≤ χ * ((S.card : ℝ) - 1)) :
    (∑ x ∈ S, (1 / (S.card : ℝ)) * ∑ σ, ρ σ * conjForm W (blockDiag tag sign x σ)) -
      (∑ x ∈ S, ∑ z ∈ S, (1 / (S.card : ℝ)) * condZ n S x z *
        ∑ σ, ∑ τ, ρ σ * ρ τ * conjForm W (blockDiag tag sign x σ * blockDiag tag sign z τ)) ≤
      χ * (Joint.lhs W - ∑ x ∈ S, (1 / (S.card : ℝ)) *
        ∑ σ, ρ σ * conjForm W (blockDiag tag sign x σ)) := by
  simp only [average_single_diag W tag sign ρ hortho, average_double_diag W tag sign ρ hortho,
    ← kernelForm_one W, ← kernelForm_sub, ← kernelForm_smul, kernelForm_sum_unweighted]
  apply kernelForm_mono
  intro k l
  simpa only [Finset.mul_sum, mul_assoc] using
    local_agreement_moment_gap hn hS (tag k) (tag l) hχ (hag k l)

end Diagonal

section BlockAveraging

variable {X C T : Type*} [Fintype X] [DecidableEq X] [Fintype T]

/-- View the coupled expectation with the block as its outermost summation index. -/
lemma blockSignPairWeight_nested (μ : Finset X → ℝ) (ρ : T → ℝ)
    (f : Finset X → (X × T) → (X × T) → ℝ) :
    ∑ j, blockSignPairWeight μ ρ j * f j.2.2 j.1 j.2.1 =
      ∑ S : Finset X, μ S * ∑ x ∈ S, ∑ z ∈ S, (1 / (S.card : ℝ)) *
        condZ (Fintype.card X) S x z * ∑ σ, ∑ τ, ρ σ * ρ τ * f S (x, σ) (z, τ) := by
  let ek : (Finset X × (X × T) × (X × T)) ≃ BlockSignPair X T :=
    ⟨fun j => (j.2.1, j.2.2, j.1), fun j => (j.2.2, j.1, j.2.1),
      fun _ => rfl, fun _ => rfl⟩
  rw [← Equiv.sum_comp ek (fun j => blockSignPairWeight μ ρ j * f j.2.2 j.1 j.2.1)]
  simp only [Fintype.sum_prod_type, ek, Equiv.coe_fn_mk, blockSignPairWeight]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : μ S = 0
  · simp [hS]
  have hsub : S ⊆ univ := subset_univ _
  have hrestrict :
      (∑ x, ∑ σ : T, ∑ z, ∑ τ : T, μ S * ((if x ∈ S then (1 : ℝ) else 0) / S.card) *
        condZ (Fintype.card X) S x z * ρ σ * ρ τ * f S (x, σ) (z, τ)) =
      ∑ x ∈ S, ∑ σ : T, ∑ z, ∑ τ : T, μ S * ((if x ∈ S then (1 : ℝ) else 0) / S.card) *
        condZ (Fintype.card X) S x z * ρ σ * ρ τ * f S (x, σ) (z, τ) :=
    (sum_subset hsub fun x _ hx => by simp [hx]).symm
  rw [hrestrict, Finset.mul_sum]
  refine sum_congr rfl fun x hx => ?_
  simp only [hx, ite_true]
  rw [Finset.sum_comm]
  have hrestrictZ :
      (∑ z, ∑ σ : T, ∑ τ : T, μ S * (1 / S.card) *
        condZ (Fintype.card X) S x z * ρ σ * ρ τ * f S (x, σ) (z, τ)) =
      ∑ z ∈ S, ∑ σ : T, ∑ τ : T, μ S * (1 / S.card) *
        condZ (Fintype.card X) S x z * ρ σ * ρ τ * f S (x, σ) (z, τ) :=
    (sum_subset hsub fun z _ hz => by
      have hzx : z ≠ x := fun h => hz (h.symm ▸ hx)
      simp [condZ, hzx, hz]).symm
  rw [hrestrictZ, Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => by ring

lemma blockSignPairWeight_first {μ : Finset X → ℝ} (hμ : IsPairLaw μ) (ρ : T → ℝ)
    (hρ : ∑ σ, ρ σ = 1) (f : Finset X → (X × T) → ℝ) :
    ∑ j, blockSignPairWeight μ ρ j * f j.2.2 j.1 =
      ∑ S : Finset X, μ S * ∑ x ∈ S, (1 / (S.card : ℝ)) * ∑ σ, ρ σ * f S (x, σ) := by
  rw [blockSignPairWeight_nested μ ρ (fun S i _ => f S i)]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : μ S = 0
  · simp [hS]
  have hn : 0 < Fintype.card X := by have := hμ.two_le_card; omega
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have he (σ : T) : ∑ τ, ρ σ * ρ τ * f S (x, σ) = ρ σ * f S (x, σ) := by
    rw [show (∑ τ, ρ σ * ρ τ * f S (x, σ)) =
      (ρ σ * f S (x, σ)) * ∑ τ, ρ τ by
        rw [Finset.mul_sum]; exact sum_congr rfl fun τ _ => by ring, hρ, mul_one]
  simp only [he, ← Finset.sum_mul]
  rw [sum_condZ_in_block hn (hμ.two_le_of_ne_zero S hS) x hx]

lemma blockSignPairWeight_swap (μ : Finset X → ℝ) (ρ : T → ℝ)
    (f : Finset X → (X × T) → (X × T) → ℝ) :
    (∑ j, blockSignPairWeight μ ρ j * f j.2.2 j.2.1 j.1) =
      ∑ j, blockSignPairWeight μ ρ j * f j.2.2 j.1 j.2.1 := by
  rw [blockSignPairWeight_nested μ ρ (fun S i j => f S j i),
    blockSignPairWeight_nested μ ρ f]
  refine sum_congr rfl fun S _ => ?_
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x hx => sum_congr rfl fun z hz => ?_
  rw [condZ_comm_on hz hx]
  congr 1
  rw [Finset.sum_comm]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => by rw [mul_comm (ρ τ) (ρ σ)]

end BlockAveraging

section Assembly

variable {X C T : Type*} [Fintype X] [DecidableEq X] [DecidableEq C] [Fintype T]

/-- The original observables sampled with the signed uniform point law. -/
noncomputable def blockSetup {μ : Finset X → ℝ} (hμ : IsPairLaw μ) (ρ : T → ℝ)
    (hρ : ∀ σ, 0 ≤ ρ σ) (hρ1 : ∑ σ, ρ σ = 1) (H : X × T → Matrix d d ℂ)
    (hH : ∀ i, (H i).IsHermitian) (hH2 : ∀ i, H i * H i = 1) : Joint.Setup d (X × T) where
  ν := signQueryWeight ρ
  ν_nonneg i := div_nonneg (hρ i.2) (Nat.cast_nonneg _)
  ν_sum := by
    have : Nonempty X := Fintype.card_pos_iff.mp (by have := hμ.two_le_card; omega)
    exact sum_signQueryWeight ρ hρ1
  B := H
  B_herm := hH
  B_sq := hH2

omit [Fintype X] [DecidableEq X] [DecidableEq C] [Fintype T] in
lemma blockDiag_comm (tag : m → X → C) (sign : T → C → ℝ) (x z : X) (σ τ : T) :
    blockDiag tag sign x σ * blockDiag tag sign z τ =
      blockDiag tag sign z τ * blockDiag tag sign x σ := by
  simp only [blockDiag, diagonal_mul_diagonal, mul_comm]

/-- The conditional moment inequalities on each block produce the actual averaged dilation gap. -/
lemma averaged_block_diagonal_gap {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    (V : Finset X → Matrix m d ℂ) (hV : ∀ S, (V S)ᴴ * V S = 1)
    (tag : Finset X → m → X → C) (sign : T → C → ℝ)
    (ρ : T → ℝ) (hρ1 : ∑ σ, ρ σ = 1)
    (hortho : ∀ c c', ∑ σ, ρ σ * (sign σ c * sign σ c') = if c = c' then 1 else 0)
    {χ : ℝ} (hχ : 0 ≤ χ)
    (hag : ∀ S, μ S ≠ 0 → ∀ k l, (∃ x ∈ S, tag S k x ≠ tag S l x) →
      ((S.filter fun x => tag S k x = tag S l x).card : ℝ) ≤ χ * ((S.card : ℝ) - 1))
    (W : κ → Matrix d d ℂ) :
    (∑ j, blockSignPairWeight μ ρ j * conjForm (conjList (V j.2.2) W)
      (blockDiag (tag j.2.2) sign j.1.1 j.1.2)) -
      (∑ j, blockSignPairWeight μ ρ j * conjForm (conjList (V j.2.2) W)
        (blockDiag (tag j.2.2) sign j.1.1 j.1.2 *
          blockDiag (tag j.2.2) sign j.2.1.1 j.2.1.2)) ≤
      χ * (Joint.lhs W - ∑ j, blockSignPairWeight μ ρ j * conjForm (conjList (V j.2.2) W)
        (blockDiag (tag j.2.2) sign j.1.1 j.1.2)) := by
  let F (S : Finset X) (i : X × T) := conjForm (conjList (V S) W)
    (blockDiag (tag S) sign i.1 i.2)
  let G (S : Finset X) (i j : X × T) := conjForm (conjList (V S) W)
    (blockDiag (tag S) sign i.1 i.2 * blockDiag (tag S) sign j.1 j.2)
  change (∑ j, blockSignPairWeight μ ρ j * F j.2.2 j.1) -
    (∑ j, blockSignPairWeight μ ρ j * G j.2.2 j.1 j.2.1) ≤
    χ * (Joint.lhs W - ∑ j, blockSignPairWeight μ ρ j * F j.2.2 j.1)
  rw [blockSignPairWeight_first hμ ρ hρ1 F, blockSignPairWeight_nested μ ρ G]
  let a (S : Finset X) := ∑ x ∈ S, (1 / (S.card : ℝ)) * ∑ σ, ρ σ * F S (x, σ)
  let b (S : Finset X) := ∑ x ∈ S, ∑ z ∈ S, (1 / (S.card : ℝ)) *
    condZ (Fintype.card X) S x z * ∑ σ, ∑ τ, ρ σ * ρ τ * G S (x, σ) (z, τ)
  change (∑ S, μ S * a S) - (∑ S, μ S * b S) ≤ χ * (Joint.lhs W - ∑ S, μ S * a S)
  have hn : 0 < Fintype.card X := by have := hμ.two_le_card; omega
  calc
    _ = ∑ S, μ S * (a S - b S) := by simp only [mul_sub, sum_sub_distrib]
    _ ≤ ∑ S, μ S * (χ * (Joint.lhs W - a S)) := by
      refine sum_le_sum fun S _ => ?_
      by_cases hz : μ S = 0
      · simp [hz]
      apply mul_le_mul_of_nonneg_left _ (hμ.nonneg S)
      have hh := local_diagonal_moment_gap hn S (hμ.two_le_of_ne_zero S hz) (conjList (V S) W)
        (tag S) sign ρ hortho hχ (hag S hz)
      rwa [lhs_lift (hV S) W] at hh
    _ = _ := by
      calc
        _ = χ * ∑ S, μ S * (Joint.lhs W - a S) := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun S _ => by ring
        _ = _ := by simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, hμ.sum_eq_one, one_mul]

variable [Nonempty d]

/-- Lemma 4.1 from exact block sampling and diagonal dilations. The one-query sign displacement
is unnormalized, so its budget is `4 e D`. Both the commutator and admissible-list conditions
are obtained for the original observables. -/
theorem rob_of_block_dilation {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    (ρ : T → ℝ) (hρ : ∀ σ, 0 ≤ ρ σ) (hρ1 : ∑ σ, ρ σ = 1)
    (H : X × T → Matrix d d ℂ) (hH : ∀ i, (H i).IsHermitian) (hH2 : ∀ i, H i * H i = 1)
    (V : Finset X → Matrix m d ℂ) (hV : ∀ S, (V S)ᴴ * V S = 1)
    (tag : Finset X → m → X → C) (sign : T → C → ℝ)
    (hsgn : ∀ σ c, sign σ c * sign σ c = 1)
    (hortho : ∀ c c', ∑ σ, ρ σ * (sign σ c * sign σ c') = if c = c' then 1 else 0)
    {χ e : ℝ} (hχ : 0 ≤ χ) (hχ1 : χ ≤ 1 / 2) (he : 0 ≤ e)
    (hag : ∀ S, μ S ≠ 0 → ∀ k l, (∃ x ∈ S, tag S k x ≠ tag S l x) →
      ((S.filter fun x => tag S k x = tag S l x).card : ℝ) ≤ χ * ((S.card : ℝ) - 1))
    (herr : ∑ S : Finset X, μ S * ∑ x ∈ S, (1 / (S.card : ℝ)) *
        ∑ σ, ρ σ * ‖Dilation.hs (blockDiag (tag S) sign x σ * V S - V S * H (x, σ))‖ ^ 2 ≤
      4 * e * Fintype.card d) :
    (blockSetup hμ ρ hρ hρ1 H hH hH2).Rob 4 (64 * e) (16 * √e) := by
  let B := blockSetup hμ ρ hρ hρ1 H hH hH2
  let q := blockSignPairWeight μ ρ
  let i₁ (j : BlockSignPair X T) := j.1
  let i₂ (j : BlockSignPair X T) := j.2.1
  let V' (j : BlockSignPair X T) := V j.2.2
  let R₁ (j : BlockSignPair X T) := blockDiag (tag j.2.2) sign j.1.1 j.1.2
  let R₂ (j : BlockSignPair X T) := blockDiag (tag j.2.2) sign j.2.1.1 j.2.1.2
  have hq : ∀ j, 0 ≤ q j := blockSignPairWeight_nonneg hμ hρ
  have hq1 : ∑ j, q j = 1 := sum_blockSignPairWeight hμ ρ hρ1
  have hind (f : (X × T) → (X × T) → ℝ) :
      ∑ j, q j * f (i₁ j) (i₂ j) = ∑ i, ∑ j, B.ν i * B.ν j * f i j :=
    blockSignPairWeight_expect hμ ρ f
  have hV' (j : BlockSignPair X T) : (V' j)ᴴ * V' j = 1 := hV j.2.2
  have hR₁ (j : BlockSignPair X T) : (R₁ j)ᴴ = R₁ j ∧ R₁ j * R₁ j = 1 :=
    ⟨(blockDiag_herm _ _ _ _).eq, blockDiag_sq _ _ hsgn _ _⟩
  have hR₂ (j : BlockSignPair X T) : (R₂ j)ᴴ = R₂ j ∧ R₂ j * R₂ j = 1 :=
    ⟨(blockDiag_herm _ _ _ _).eq, blockDiag_sq _ _ hsgn _ _⟩
  let f (S : Finset X) (i : X × T) :=
    ‖Dilation.hs (blockDiag (tag S) sign i.1 i.2 * V S - V S * H i)‖ ^ 2
  have h₁ : ∑ j, q j * ‖Dilation.hs (R₁ j * V' j - V' j * H (i₁ j))‖ ^ 2 ≤
      4 * e * Fintype.card d := by
    change ∑ j, blockSignPairWeight μ ρ j * f j.2.2 j.1 ≤ _
    rw [blockSignPairWeight_first hμ ρ hρ1 f]
    exact herr
  have h₂ : ∑ j, q j * ‖Dilation.hs (R₂ j * V' j - V' j * H (i₂ j))‖ ^ 2 ≤
      4 * e * Fintype.card d := by
    change ∑ j, blockSignPairWeight μ ρ j * (fun S i _ => f S i) j.2.2 j.2.1 j.1 ≤ _
    rw [blockSignPairWeight_swap μ ρ (fun S i _ => f S i)]
    exact h₁
  change B.Rob _ _ _
  refine ⟨?_, fun k W hWh _ hW => ?_⟩
  · rw [← hind]
    have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
    have hbound := Dilation.commutator_bound q hq V' hV' R₁ R₂
      (fun j => H (i₁ j)) (fun j => H (i₂ j)) hR₁ hR₂
      (fun j => ⟨(hH _).eq, hH2 _⟩) (fun j => ⟨(hH _).eq, hH2 _⟩)
      (fun j => blockDiag_comm (tag j.2.2) sign j.1.1 j.2.1.1 j.1.2 j.2.1.2)
      (e := e * Fintype.card d) (by simpa only [mul_assoc] using h₁)
      (by simpa only [mul_assoc] using h₂)
    change ∑ j, q j * (Joint.hs (H (i₁ j) * H (i₂ j) - H (i₂ j) * H (i₁ j)) / Fintype.card d) ≤ _
    simp only [hs_eq_dilation_norm_sq, ← mul_div_assoc, ← Finset.sum_div]
    exact (div_le_iff₀ hd).mpr (by simpa only [mul_assoc] using hbound)
  · have hWh' (a : Fin k) : (W a)ᴴ = W a := (hWh a).eq
    have hAdm : Joint.Setup.Adm W := by constructor <;> simpa only [hWh'] using hW
    apply list_bound_from_moment_gap B W hχ1
    exact moment_gap_of_joint_dilation B q hq hq1 i₁ i₂ hind V' hV' R₁ R₂
      (fun j => by rw [(hR₁ j).1, (hR₁ j).2]) (fun j => by rw [(hR₂ j).1, (hR₂ j).2])
      W hAdm hχ he h₁ h₂ (averaged_block_diagonal_gap hμ V hV tag sign ρ hρ1 hortho hχ hag W)

end Assembly

section POVMInterface

variable {X C T G : Type*} [Fintype X] [DecidableEq X] [DecidableEq C] [Fintype T]
  [Fintype G] [DecidableEq G] [Nonempty d]

/-- Alice's sign observable derived from her word measurement. -/
noncomputable def aliceSign (A : G → Matrix d d ℂ) (tag : G → X → C) (sign : T → C → ℝ)
    (x : X) (σ : T) : Matrix d d ℂ :=
  ∑ g, (sign σ (tag g x) : ℂ) • A g

omit [Fintype X] [DecidableEq X] [DecidableEq C] [Fintype T] [Nonempty d] in
/-- Compressing the diagonal sign matrix in the Naimark dilation gives Alice's actual binary
observable, independently for every block. -/
lemma naimark_aliceSign {A : G → Matrix d d ℂ} (hA : Comparison.IsPOVM A)
    (tag : G → X → C) (sign : T → C → ℝ) (x : X) (σ : T) :
    (Dilation.naimarkV A)ᴴ * blockDiag (fun k : d × G => tag k.2) sign x σ *
      Dilation.naimarkV A = aliceSign A tag sign x σ := by
  have hdiag : blockDiag (fun k : d × G => tag k.2) sign x σ =
      ∑ g, (sign σ (tag g x) : ℂ) • Dilation.naimarkE (n := d) g := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blockDiag, Dilation.naimarkE]
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq]
      rw [sum_eq_single i.2]
      · simp
      · intro g _ hg
        rw [ite_eq_right (Ne.symm hg), mul_zero]
      · intro hg
        exact (hg (mem_univ i.2)).elim
    · rw [diagonal_apply_ne _ hij]
      exact (sum_eq_zero fun g _ => by rw [diagonal_apply_ne _ hij, mul_zero]).symm
  rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, (Dilation.naimark hA).2.2.2, aliceSign]

/-- The conditional sign error against Bob's original binary observable on the normalized
tracial vector. -/
noncomputable def signDisagreement (A : G → Matrix d d ℂ) (tag : G → X → C)
    (sign : T → C → ℝ) (H : X × T → Matrix d d ℂ) (x : X) (σ : T) : ℝ :=
  (1 - (aliceSign A tag sign x σ * H (x, σ)).trace.re / Fintype.card d) / 2

omit [Fintype X] [DecidableEq X] [DecidableEq C] [Fintype T] in
/-- The exact sign displacement for the Naimark dilation of a block POVM. -/
lemma naimark_sign_displacement {A : G → Matrix d d ℂ} (hA : Comparison.IsPOVM A)
    (tag : G → X → C) (sign : T → C → ℝ)
    (hsgn : ∀ σ c, sign σ c * sign σ c = 1) (H : X × T → Matrix d d ℂ)
    (x : X) (σ : T) (hH : (H (x, σ)).IsHermitian) (hH2 : H (x, σ) * H (x, σ) = 1) :
    ‖Dilation.hs (blockDiag (fun k : d × G => tag k.2) sign x σ * Dilation.naimarkV A -
      Dilation.naimarkV A * H (x, σ))‖ ^ 2 =
      4 * Fintype.card d * signDisagreement A tag sign H x σ := by
  rw [Dilation.sign_expansion (Dilation.naimark hA).1 (blockDiag_herm _ _ _ _).eq
    (blockDiag_sq _ _ hsgn _ _) hH.eq hH2, naimark_aliceSign hA]
  unfold signDisagreement
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  ring

omit [DecidableEq G] in
/-- The spectral conclusion of Lemma 4.1 directly for finite block POVMs and their sign-loss
bound. Alice needs no common isometry between different blocks. -/
theorem rob_of_block_POVM {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    (ρ : T → ℝ) (hρ : ∀ σ, 0 ≤ ρ σ) (hρ1 : ∑ σ, ρ σ = 1)
    (H : X × T → Matrix d d ℂ) (hH : ∀ i, (H i).IsHermitian) (hH2 : ∀ i, H i * H i = 1)
    (A : Finset X → G → Matrix d d ℂ) (hA : ∀ S, Comparison.IsPOVM (A S))
    (tag : Finset X → G → X → C) (sign : T → C → ℝ)
    (hsgn : ∀ σ c, sign σ c * sign σ c = 1)
    (hortho : ∀ c c', ∑ σ, ρ σ * (sign σ c * sign σ c') = if c = c' then 1 else 0)
    {χ e : ℝ} (hχ : 0 ≤ χ) (hχ1 : χ ≤ 1 / 2) (he : 0 ≤ e)
    (hag : ∀ S, μ S ≠ 0 → ∀ g h, (∃ x ∈ S, tag S g x ≠ tag S h x) →
      ((S.filter fun x => tag S g x = tag S h x).card : ℝ) ≤ χ * ((S.card : ℝ) - 1))
    (hloss : ∑ S : Finset X, μ S * ∑ x ∈ S, (1 / (S.card : ℝ)) *
        ∑ σ, ρ σ * signDisagreement (A S) (tag S) sign H x σ ≤ e) :
    (blockSetup hμ ρ hρ hρ1 H hH hH2).Rob 4 (64 * e) (16 * √e) := by
  classical
  apply rob_of_block_dilation hμ ρ hρ hρ1 H hH hH2 (fun S => Dilation.naimarkV (A S))
    (fun S => (Dilation.naimark (hA S)).1) (fun S (k : d × G) => tag S k.2) sign hsgn hortho
    hχ hχ1 he
    (fun S hS k l => hag S hS k.2 l.2)
  have hscale (S : Finset X) (x : X) (σ : T) :=
    naimark_sign_displacement (hA S) (tag S) sign hsgn H x σ (hH _) (hH2 _)
  simp only [hscale]
  calc
    _ = (4 * Fintype.card d : ℝ) *
        (∑ S : Finset X, μ S * ∑ x ∈ S, (1 / (S.card : ℝ)) *
          ∑ σ, ρ σ * signDisagreement (A S) (tag S) sign H x σ) := by
      simp only [Finset.mul_sum]
      exact sum_congr rfl fun S _ => sum_congr rfl fun x _ => sum_congr rfl fun σ _ => by ring
    _ ≤ (4 * Fintype.card d : ℝ) * e := mul_le_mul_of_nonneg_left hloss (by positivity)
    _ = _ := by ring

end POVMInterface

end Papers.LowTotalDegree.TracialSpectral
