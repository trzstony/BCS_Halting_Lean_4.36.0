module

public import Papers.LowTotalDegree.DualWitness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# One cut controls all the errors (`label-free-final`, Section 3, "One ratio")

Source: revised `label-free-final.tex`, Section 3, paragraph "One ratio".

For the dual witness `H` and a threshold `t` let `P_t = 1{H < t}`. In an eigenbasis of `H`,
`𝓔(P_t) = (1/4D) E_i ∑_{j,k} |(B_i)_{jk}|² |1{h_j<t} − 1{h_k<t}|`. Integrating over
`0 < t < T = 1 − c/2`, the energy integral is at most
`(1/4D) E_i ∑_{j,k} |(B_i)_{jk}|² |h_j − h_k|`, which Cauchy–Schwarz bounds by
`¼ √(E_i ‖[B_i,H]‖²_2)`, while `∫ τP_t ≥ T − τH > c/2`.
So some `t` has `𝓔(P_t) + κ < λ τP_t` (`κ = √ε + ζ`), in particular `P_t ≠ 0`.
Every unit vector `u` in the range of `P_t` has `E_i |⟨u, B_i u⟩| ≤ ⟨u, H u⟩ ≤ T`.

We represent the range of `P_t` by the isometry `V : ℂ^{n} → ℂ^D` whose columns are the
eigenvectors with eigenvalue below `t`.

## Main results

* `integral_chi`, `integral_abs_chi_sub_le` — the two interval integrals.
* `Setup.exists_cut` — the cut.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset MeasureTheory Choi ChoiMap
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ### Two interval integrals -/

/-- The step `1{h < t}`. -/
noncomputable def chi (h t : ℝ) : ℝ := if h < t then 1 else 0

lemma chi_eq (h : ℝ) : chi h = (Set.Ioi h).indicator (fun _ => (1 : ℝ)) := by
  ext t; simp [chi, Set.indicator, Set.mem_Ioi]

lemma chi_nonneg (h t : ℝ) : 0 ≤ chi h t := by unfold chi; split_ifs <;> norm_num

lemma monotone_chi (h : ℝ) : Monotone (chi h) := by
  intro a b hab
  unfold chi
  by_cases h1 : h < a
  · have h2 : h < b := h1.trans_le hab
    simp [h1, h2]
  · by_cases h2 : h < b <;> simp [h1, h2]

lemma chi_sub_sq (a b t : ℝ) : (chi a t - chi b t) ^ 2 = |chi a t - chi b t| := by
  unfold chi; split_ifs <;> norm_num

lemma integral_chi (h T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, chi h t = max (T - max 0 h) 0 := by
  rw [intervalIntegral.integral_of_le hT, chi_eq, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_comm, Set.Ioc_inter_Ioi,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal']

lemma integral_chi_ge {h T : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) :
    T - h ≤ ∫ t in (0 : ℝ)..T, chi h t := by
  rw [integral_chi h T hT, max_eq_right hh]; exact le_max_left _ _

lemma intervalIntegrable_abs_chi (a b T : ℝ) :
    IntervalIntegrable (fun t => |chi a t - chi b t|) volume 0 T :=
  ((monotone_chi a).intervalIntegrable.sub (monotone_chi b).intervalIntegrable).abs

lemma integral_abs_chi_sub_le {T : ℝ} (hT : 0 ≤ T) (a b : ℝ) :
    ∫ t in (0 : ℝ)..T, |chi a t - chi b t| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · have := this b a (le_of_not_ge hab)
    simpa only [abs_sub_comm] using this
  have e : ∀ t, |chi a t - chi b t| = chi a t - chi b t := fun t => by
    unfold chi
    by_cases h1 : a < t
    · by_cases h2 : b < t <;> simp [h1, h2]
    · have h2 : ¬ b < t := fun h => h1 (lt_of_le_of_lt hab h)
      simp [h1, h2]
  simp only [e]
  rw [intervalIntegral.integral_sub ((monotone_chi a).intervalIntegrable)
    ((monotone_chi b).intervalIntegrable), integral_chi a T hT, integral_chi b T hT]
  rw [abs_of_nonpos (by linarith : a - b ≤ 0)]
  simp only [max_def]
  split_ifs <;> linarith

/-- A sum over a subtype is a sum of `if`s. -/
lemma sum_subtype_ite {α M : Type*} [Fintype α] [AddCommMonoid M] (p : α → Prop)
    [DecidablePred p] [Fintype {a // p a}] (f : α → M) :
    ∑ a : {a // p a}, f a = ∑ a, if p a then f a else 0 := by
  rw [← Finset.sum_subtype (univ.filter p) (by simp) f, Finset.sum_filter]

/-! ### The spectral projections of `H` -/

section Below

variable {d : Type*} [Fintype d] [DecidableEq d] {H : Matrix d d ℂ} (hH : H.IsHermitian)

/-- The eigen-indices of `H` below `t`. -/
abbrev Below (t : ℝ) := {k : d // Spec.ev hH k < t}

/-- The isometry onto the span of the eigenvectors of `H` below `t`. -/
noncomputable def Vb (t : ℝ) : Matrix d (Below hH t) ℂ := Matrix.of fun a k => Spec.e hH k.1 a

lemma Vb_isom (t : ℝ) : (Vb hH t)ᴴ * Vb hH t = 1 := by
  ext j k
  have h := Spec.orth hH j.1 k.1
  simp only [dotProduct, Pi.star_apply] at h
  simp only [Matrix.mul_apply, Vb, conjTranspose_apply, of_apply]
  rw [h]
  by_cases hjk : j = k
  · subst hjk; simp
  · have : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
    rw [one_apply_ne hjk]
    simp [this]

/-- `V V^* = P_t = 1{H < t}`. -/
lemma Vb_proj (t : ℝ) : Vb hH t * (Vb hH t)ᴴ = Spec.fc hH (fun x => chi x t) := by
  ext a b
  simp only [Matrix.mul_apply, Vb, conjTranspose_apply, of_apply, Spec.fc, Matrix.sum_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  rw [sum_subtype_ite (fun k => Spec.ev hH k < t)
    (fun k => Spec.e hH k a * star (Spec.e hH k b))]
  refine sum_congr rfl fun k _ => ?_
  unfold chi
  split_ifs <;> simp

lemma card_Below (t : ℝ) : (Fintype.card (Below hH t) : ℝ) = ∑ k, chi (Spec.ev hH k) t := by
  rw [Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

lemma nsq_e (k : d) : nsq (Spec.e hH k) = 1 := by
  have h := nsq_eq (Spec.e hH k)
  rw [ip, Spec.orth] at h
  simp only [↓reduceIte] at h
  exact_mod_cast h

lemma trace_re_eq_sum_ev : H.trace.re = ∑ k, Spec.ev hH k := by
  conv_lhs => rw [← Spec.fc_id hH]
  simp only [Spec.fc, trace_sum, trace_smul, trace_vecMulVec', nsq_e, smul_eq_mul,
    Complex.ofReal_one, mul_one, Complex.re_sum, Complex.ofReal_re, id]

/-- The weights `w_{jk} = |⟨e_k, M e_j⟩|²`. -/
noncomputable def wt (M : Matrix d d ℂ) (j k : d) : ℝ :=
  Complex.normSq (ip (Spec.e hH k) (M *ᵥ Spec.e hH j))

lemma wt_nonneg (M : Matrix d d ℂ) (j k : d) : 0 ≤ wt hH M j k := Complex.normSq_nonneg _

lemma sum_wt (M : Matrix d d ℂ) : ∑ j, ∑ k, wt hH M j k = hs M := by
  rw [Spec.hs_eq_sum_mulVec hH]
  refine sum_congr rfl fun j _ => ?_
  rw [Spec.nsq_eq_sum hH]
  rfl

lemma hs_comm_P (M : Matrix d d ℂ) (t : ℝ) :
    hs (M * (Vb hH t * (Vb hH t)ᴴ) - Vb hH t * (Vb hH t)ᴴ * M) =
      ∑ j, ∑ k, wt hH M j k * |chi (Spec.ev hH j) t - chi (Spec.ev hH k) t| := by
  rw [Vb_proj, Spec.hs_comm_fc]
  simp only [chi_sub_sq]
  rfl

lemma hs_comm_H (M : Matrix d d ℂ) :
    hs (M * H - H * M) = ∑ j, ∑ k, wt hH M j k * (Spec.ev hH j - Spec.ev hH k) ^ 2 := by
  have := Spec.hs_comm_fc hH M id
  rw [Spec.fc_id] at this
  exact this

/-- Cauchy–Schwarz: `∑ w_{jk} |h_j − h_k| ≤ ‖M‖₂ ‖[M, H]‖₂`. -/
lemma sum_wt_abs_le (M : Matrix d d ℂ) :
    ∑ j, ∑ k, wt hH M j k * |Spec.ev hH j - Spec.ev hH k| ≤
      √(hs M) * √(hs (M * H - H * M)) := by
  rw [← sum_wt hH M, hs_comm_H hH M]
  have := Real.sum_sqrt_mul_sqrt_le (univ : Finset (d × d)) (f := fun p => wt hH M p.1 p.2)
    (g := fun p => wt hH M p.1 p.2 * (Spec.ev hH p.1 - Spec.ev hH p.2) ^ 2)
    (fun p => wt_nonneg hH M _ _) (fun p => mul_nonneg (wt_nonneg hH M _ _) (sq_nonneg _))
  simp only [← Finset.univ_product_univ, Finset.sum_product] at this
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_)) this
  rw [Real.sqrt_mul (wt_nonneg hH M _ _), Real.sqrt_sq_eq_abs, ← mul_assoc,
    Real.mul_self_sqrt (wt_nonneg hH M _ _)]

end Below

/-! ### The cut -/

namespace Setup

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι] (S : Setup d ι)

lemma hs_B (i : ι) : hs (S.B i) = Fintype.card d := by
  rw [hs_eq_trace_re, S.Bstar, S.B_sq, trace_one, Complex.natCast_re]

/-- The energy of the projection `P_t`. -/
noncomputable def energyP {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) : ℝ :=
  S.energy (fun _ : Unit => Vb hH t * (Vb hH t)ᴴ)

lemma energyP_eq {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) :
    S.energyP hH t = 1 / 4 * ∑ i, S.ν i * ((∑ j, ∑ k, wt hH (S.B i) j k *
      |chi (Spec.ev hH j) t - chi (Spec.ev hH k) t|) / Fintype.card d) := by
  simp only [energyP, energy, lhs, Finset.univ_unique, Finset.sum_singleton]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hs_comm_P]

lemma energyP_nonneg {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) : 0 ≤ S.energyP hH t :=
  S.energy_nonneg _

/-- **The cut** (Section 3, "One ratio"). -/
theorem exists_cut [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (hP : H.PosSemidef)
    (hHs : ∀ s, (H - S.As s).PosSemidef) {c κ μ Ebd : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ)
    (hμ : 0 < μ) (hτ : tauR H < 1 - c)
    (hE : ∑ i, S.ν i * hs (H * S.B i - S.B i * H) ≤ Fintype.card d * Ebd) :
    ∃ t : ℝ, t ≤ 1 - c / 2 ∧ Nonempty (Below hH t) ∧
      S.energyP hH t + κ ≤ ((√Ebd / 2 + 2 * κ) / c + μ) *
        (Fintype.card (Below hH t) / Fintype.card d) ∧
      ∀ u : Below hH t → ℂ, ∑ i, S.ν i * |(star (Vb hH t *ᵥ u) ⬝ᵥ
        (S.B i *ᵥ (Vb hH t *ᵥ u))).re| ≤ (1 - c / 2) * nsq u := by
  set T := 1 - c / 2 with hTdef
  set lam := (√Ebd / 2 + 2 * κ) / c + μ with hlam
  have hD : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  have hτ0 : 0 ≤ tauR H := by
    unfold tauR
    exact div_nonneg (Complex.nonneg_iff.mp hP.trace_nonneg).1 hD.le
  have hT : 0 ≤ T := by linarith
  have hlam0 : 0 < lam := by
    have : 0 ≤ (√Ebd / 2 + 2 * κ) / c := div_nonneg (by positivity) hc.le
    linarith
  have hev : ∀ k, 0 ≤ Spec.ev hH k := Spec.ev_nonneg hH hP
  -- the integrand
  set w : ι → d → d → ℝ := fun i => wt hH (S.B i)
  set Φ : ℝ → ℝ := fun t =>
    1 / 4 * ∑ i, S.ν i * ((∑ j, ∑ k, w i j k * |chi (Spec.ev hH j) t - chi (Spec.ev hH k) t|) /
      Fintype.card d) + κ - lam * ((∑ k, chi (Spec.ev hH k) t) / Fintype.card d)
  have hI1 : ∀ j k, IntervalIntegrable
      (fun t => |chi (Spec.ev hH j) t - chi (Spec.ev hH k) t|) volume 0 T :=
    fun j k => intervalIntegrable_abs_chi _ _ _
  have hI2 : ∀ k, IntervalIntegrable (fun t => chi (Spec.ev hH k) t) volume 0 T :=
    fun k => (monotone_chi _).intervalIntegrable
  have hIX : ∀ i, IntervalIntegrable (fun t => ∑ j, ∑ k, w i j k *
      |chi (Spec.ev hH j) t - chi (Spec.ev hH k) t|) volume 0 T := fun i => by
    have := IntervalIntegrable.sum univ fun j _ => IntervalIntegrable.sum univ fun k _ =>
      (hI1 j k).const_mul (w i j k)
    convert this using 1
    funext t
    simp only [Finset.sum_apply]
  have hIC : IntervalIntegrable (fun t => ∑ k, chi (Spec.ev hH k) t) volume 0 T := by
    have := IntervalIntegrable.sum univ fun k _ => hI2 k
    convert this using 1
    funext t
    simp only [Finset.sum_apply]
  have hIS : IntervalIntegrable (fun t => ∑ i, S.ν i * ((∑ j, ∑ k, w i j k *
      |chi (Spec.ev hH j) t - chi (Spec.ev hH k) t|) / Fintype.card d)) volume 0 T := by
    have := IntervalIntegrable.sum univ fun i _ => ((hIX i).div_const
      (Fintype.card d : ℝ)).const_mul (S.ν i)
    convert this using 1
    funext t
    simp only [Finset.sum_apply]
  -- the integral of the energy part
  have hX : ∀ i, ∫ t in (0 : ℝ)..T, (∑ j, ∑ k, w i j k *
      |chi (Spec.ev hH j) t - chi (Spec.ev hH k) t|) ≤
      √(Fintype.card d) * √(hs (H * S.B i - S.B i * H)) := fun i => by
    rw [intervalIntegral.integral_finsetSum fun j _ => by
      have := IntervalIntegrable.sum univ fun k _ => (hI1 j k).const_mul (w i j k)
      convert this using 1
      funext t
      simp only [Finset.sum_apply]]
    have h1 : ∀ j, ∫ t in (0 : ℝ)..T, ∑ k, w i j k *
        |chi (Spec.ev hH j) t - chi (Spec.ev hH k) t| ≤
        ∑ k, w i j k * |Spec.ev hH j - Spec.ev hH k| := fun j => by
      rw [intervalIntegral.integral_finsetSum fun k _ => (hI1 j k).const_mul (w i j k)]
      refine sum_le_sum fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_abs_chi_sub_le hT _ _) (wt_nonneg hH _ _ _)
    refine (sum_le_sum fun j _ => h1 j).trans ?_
    have := sum_wt_abs_le hH (S.B i)
    rw [S.hs_B, ← hs_neg, neg_sub] at this
    exact this
  have hC : (Fintype.card d : ℝ) * (T - tauR H) ≤
      ∫ t in (0 : ℝ)..T, ∑ k, chi (Spec.ev hH k) t := by
    rw [intervalIntegral.integral_finsetSum fun k _ => hI2 k]
    have : (Fintype.card d : ℝ) * (T - tauR H) = ∑ k, (T - Spec.ev hH k) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul, ←
        trace_re_eq_sum_ev hH, tauR]
      field_simp
    rw [this]
    exact sum_le_sum fun k _ => integral_chi_ge hT (hev k)
  -- Jensen
  have hjen : ∑ i, S.ν i * √(hs (H * S.B i - S.B i * H)) ≤ √(Fintype.card d * Ebd) :=
    (wsum_sqrt_le S.ν _ S.ν_nonneg S.ν_sum fun i => hs_nonneg _).trans (Real.sqrt_le_sqrt hE)
  have hΦint : ∫ t in (0 : ℝ)..T, Φ t < 0 := by
    have e : ∫ t in (0 : ℝ)..T, Φ t = 1 / 4 * ∑ i, S.ν i * ((∫ t in (0 : ℝ)..T,
        (∑ j, ∑ k, w i j k * |chi (Spec.ev hH j) t - chi (Spec.ev hH k) t|)) /
          Fintype.card d) + κ * T - lam * ((∫ t in (0 : ℝ)..T, ∑ k, chi (Spec.ev hH k) t) /
            Fintype.card d) := by
      simp only [Φ]
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div]
      · simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
          smul_eq_mul, sub_zero]
        ring
      · exact fun i _ => (hIX i).div_const _ |>.const_mul _
      · exact hIS.const_mul _
      · exact intervalIntegrable_const
      · exact (hIS.const_mul _).add intervalIntegrable_const
      · exact (hIC.div_const _).const_mul _
    rw [e]
    have h1 : ∑ i, S.ν i * ((∫ t in (0 : ℝ)..T, (∑ j, ∑ k, w i j k *
        |chi (Spec.ev hH j) t - chi (Spec.ev hH k) t|)) / Fintype.card d) ≤ √Ebd := by
      calc _ ≤ ∑ i, S.ν i * (√(Fintype.card d) * √(hs (H * S.B i - S.B i * H)) /
            Fintype.card d) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hX i) hD.le) (S.ν_nonneg i)
        _ = √(Fintype.card d) / Fintype.card d *
            ∑ i, S.ν i * √(hs (H * S.B i - S.B i * H)) := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ ≤ √(Fintype.card d) / Fintype.card d * √(Fintype.card d * Ebd) :=
          mul_le_mul_of_nonneg_left hjen (by positivity)
        _ = √Ebd := by
          rw [Real.sqrt_mul hD.le, ← mul_assoc, div_mul_eq_mul_div,
            Real.mul_self_sqrt hD.le, div_self hD.ne', one_mul]
    have h2 : T - tauR H ≤ (∫ t in (0 : ℝ)..T, ∑ k, chi (Spec.ev hH k) t) / Fintype.card d := by
      rw [le_div_iff₀ hD]; linarith
    have h3 : c / 2 < T - tauR H := by linarith
    have h4 : lam * (c / 2) = √Ebd / 4 + κ + μ * c / 2 := by
      simp only [lam]; field_simp; ring
    have h5 : κ * T ≤ κ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hlam0.le, mul_lt_mul_of_pos_left h3 hlam0]
  -- some threshold has negative integrand
  obtain ⟨t, ht, hneg⟩ : ∃ t ∈ Set.Icc 0 T, Φ t < 0 := by
    by_contra hcon
    push Not at hcon
    have := intervalIntegral.integral_nonneg (μ := volume) hT fun t ht => hcon t ht
    linarith
  have hEP : S.energyP hH t = 1 / 4 * ∑ i, S.ν i * ((∑ j, ∑ k, w i j k *
      |chi (Spec.ev hH j) t - chi (Spec.ev hH k) t|) / Fintype.card d) := S.energyP_eq hH t
  have hcard : (Fintype.card (Below hH t) : ℝ) / Fintype.card d =
      (∑ k, chi (Spec.ev hH k) t) / Fintype.card d := by rw [card_Below]
  have hmain : S.energyP hH t + κ < lam * (Fintype.card (Below hH t) / Fintype.card d) := by
    rw [hEP, hcard]; simp only [Φ] at hneg; linarith
  refine ⟨t, ht.2, ?_, hmain.le, fun u => ?_⟩
  · by_contra hne
    rw [not_nonempty_iff] at hne
    have : (Fintype.card (Below hH t) : ℝ) = 0 := by simp [Fintype.card_eq_zero]
    rw [this, zero_div, mul_zero] at hmain
    linarith [S.energyP_nonneg hH t]
  -- the uncertainty bound
  set V := Vb hH t
  set v := V *ᵥ u
  have hnsq : nsq v = nsq u := by
    have := nsq_mulVec' V u
    rw [Vb_isom, one_mulVec, show star u ⬝ᵥ u = ip u u from rfl, ← nsq_eq] at this
    exact_mod_cast this
  have hHv : (star v ⬝ᵥ (H *ᵥ v)).re ≤ T * nsq u := by
    have hHV : H * V = V * diagonal (fun k : Below hH t => (Spec.ev hH k.1 : ℂ)) := by
      ext a k
      have := congrFun (Spec.mulVec_e hH k.1) a
      simp only [Matrix.mul_apply, V, Vb, of_apply, diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simpa [mulVec, dotProduct, Pi.smul_apply, mul_comm] using this
    have hVi : Vᴴ * V = 1 := Vb_isom hH t
    have e : star v ⬝ᵥ (H *ᵥ v) =
        ∑ k : Below hH t, (Spec.ev hH k.1 : ℂ) * star (u k) * u k := by
      have h1 : H *ᵥ v = V *ᵥ (diagonal (fun k : Below hH t => (Spec.ev hH k.1 : ℂ)) *ᵥ u) := by
        simp only [v, mulVec_mulVec, hHV]
      rw [h1, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hVi, one_mulVec]
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
      exact sum_congr rfl fun k _ => by ring
    rw [e, Complex.re_sum]
    have : ∀ k : Below hH t, ((Spec.ev hH k.1 : ℂ) * star (u k) * u k).re ≤
        t * Complex.normSq (u k) := fun k => by
      rw [mul_assoc, Complex.re_ofReal_mul, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right k.2.le (Complex.normSq_nonneg _)
    calc _ ≤ ∑ k : Below hH t, t * Complex.normSq (u k) := sum_le_sum fun k _ => this k
      _ = t * nsq u := by rw [← Finset.mul_sum]; rfl
      _ ≤ T * nsq u := mul_le_mul_of_nonneg_right ht.2 (nsq_nonneg u)
  -- choose the signs
  set s : ι → Bool := fun i => decide (0 ≤ (star v ⬝ᵥ (S.B i *ᵥ v)).re)
  have hAs : (star v ⬝ᵥ (S.As s *ᵥ v)).re =
      ∑ i, S.ν i * |(star v ⬝ᵥ (S.B i *ᵥ v)).re| := by
    simp only [As, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      Complex.re_sum, Complex.re_ofReal_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
    congr 1
    simp only [s, sgn]
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      rw [abs_of_nonneg h, one_mul]
    · simp only [decide_eq_true_eq, not_le] at h
      rw [abs_of_neg h]; ring
  have hle := re_qf_nonneg (hHs s) v
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at hle
  rw [← hAs]
  linarith

end Setup

end Papers.LowTotalDegree.Joint
