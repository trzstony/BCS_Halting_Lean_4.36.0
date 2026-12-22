module

public import Papers.LowTotalDegree.Cut
public import Papers.LowTotalDegree.Closing
import Mathlib.Tactic

/-!
# Exact form of the spectral-cut bound

The interval argument in `Cut` gives a cut with an arbitrarily small positive addition to its
ratio bound. The set of cut profiles is finite, so the bound holds without this addition,
including when both the commutator error and the slack are zero. The dual witness then gives
the bound in `eq:cut` of Section 3 of the revised `label-free-final`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi
open scoped ComplexOrder

private theorem exists_of_finite_profiles {α β : Type*} [Finite β]
    (profile : α → β) (good : α → Prop) (cost : β → ℝ) (a : ℝ)
    (h : ∀ δ > 0, ∃ t, good t ∧ cost (profile t) ≤ a + δ) :
    ∃ t, good t ∧ cost (profile t) ≤ a := by
  classical
  have := Fintype.ofFinite β
  let attainable : Finset β := univ.filter (fun b => ∃ t, good t ∧ profile t = b)
  have hmem (t : α) (ht : good t) : profile t ∈ attainable :=
    mem_filter.mpr ⟨mem_univ _, t, ht, rfl⟩
  obtain ⟨t₁, ht₁, _⟩ := h 1 zero_lt_one
  obtain ⟨b, hb, hmin⟩ := exists_min_image attainable cost ⟨_, hmem t₁ ht₁⟩
  obtain ⟨t, ht, heq⟩ := (mem_filter.mp hb).2
  refine ⟨t, ht, ?_⟩
  rw [heq]
  by_contra! hgt
  obtain ⟨u, hu, hcost⟩ := h ((cost b - a) / 2) (by linarith)
  linarith [hmin _ (hmem u hu)]

variable {d : Type*} [Fintype d] [DecidableEq d]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalized trace (relative rank) of the threshold projection. -/
noncomputable def cutMass {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) : ℝ :=
  (Fintype.card (Below hH t) : ℝ) / Fintype.card d

lemma cutMass_eq_tauR {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) :
    cutMass hH t = Setup.tauR (Vb hH t * (Vb hH t)ᴴ) := by
  rw [cutMass, Setup.tauR, trace_mul_comm, Vb_isom, trace_one, Complex.natCast_re]

lemma cutMass_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ)
    (ht : Nonempty (Below hH t)) : 0 < cutMass hH t := by
  have : Nonempty (Below hH t) := ht
  exact div_pos (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Below hH t)))
    (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card d))

lemma cutMass_le_one [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) :
    cutMass hH t ≤ 1 := by
  have hD : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  rw [cutMass, div_le_iff₀ hD, one_mul]
  exact_mod_cast Fintype.card_le_of_injective (Subtype.val : Below hH t → d) Subtype.val_injective

namespace Setup

variable (S : Setup d ι)

omit [DecidableEq ι] in
/-- Singleton-list energy in terms of the averaged unnormalized commutator squares. -/
lemma energy_single_raw (X : Matrix d d ℂ) :
    S.energy (fun _ : Unit => X) =
      (∑ i, S.ν i * hs (X * S.B i - S.B i * X)) / (4 * Fintype.card d) := by
  have e (i : ι) : hs (S.B i * X - X * S.B i) = hs (X * S.B i - S.B i * X) := by
    rw [← hs_neg (X * S.B i - S.B i * X), neg_sub]
  simp only [energy, lhs, Finset.univ_unique, Finset.sum_singleton, e]
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  ring

/-- The normalized real absolute expectation of the compressed observables on a vector. -/
noncomputable def cutBias {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ)
    (u : Below hH t → ℂ) : ℝ :=
  ∑ i, S.ν i * |(star (Vb hH t *ᵥ u) ⬝ᵥ (S.B i *ᵥ (Vb hH t *ᵥ u))).re|

omit [DecidableEq ι] in
/-- The cut's uncertainty statistic can be computed using the compressed observables. -/
lemma cutBias_eq_compressed {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ)
    (u : Below hH t → ℂ) :
    S.cutBias hH t u = ∑ i, S.ν i *
      |(star u ⬝ᵥ (((Vb hH t)ᴴ * S.B i * Vb hH t) *ᵥ u)).re| := by
  unfold cutBias
  refine sum_congr rfl fun i _ => ?_
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

omit [DecidableEq ι] in
/-- The two-vector sign estimate used in Section 4's product-overlap bound. -/
lemma cut_signCorrelation_le {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ)
    {a : ℝ} (hb : ∀ u : Below hH t → ℂ, S.cutBias hH t u ≤ a * nsq u)
    (u v : Below hH t → ℂ) (hu : nsq u = 1) (hv : nsq v = 1) :
    ∑ i, S.ν i *
      (star (Vb hH t *ᵥ u) ⬝ᵥ (S.B i *ᵥ (Vb hH t *ᵥ u))).re *
      (star (Vb hH t *ᵥ v) ⬝ᵥ (S.B i *ᵥ (Vb hH t *ᵥ v))).re ≤ a := by
  classical
  let U := Vb hH t *ᵥ u
  let V := Vb hH t *ᵥ v
  have hV : nsq V = 1 := by
    have h := congrArg Complex.re (nsq_mulVec' (Vb hH t) v)
    rw [Complex.ofReal_re, Vb_isom, one_mulVec, ← nsq_eq_re] at h
    exact h.trans hv
  have hVabs (i : ι) : |(star V ⬝ᵥ (S.B i *ᵥ V)).re| ≤ 1 := by
    calc _ ≤ ‖star V ⬝ᵥ (S.B i *ᵥ V)‖ := Complex.abs_re_le_norm _
      _ ≤ nsq V := S.abs_qf_B_le i V
      _ = 1 := hV
  calc
    _ ≤ S.cutBias hH t u := by
      unfold cutBias
      refine sum_le_sum fun i _ => ?_
      change S.ν i * (star U ⬝ᵥ (S.B i *ᵥ U)).re *
        (star V ⬝ᵥ (S.B i *ᵥ V)).re ≤ S.ν i * |(star U ⬝ᵥ (S.B i *ᵥ U)).re|
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (S.ν_nonneg i)
      calc
        _ ≤ |(star U ⬝ᵥ (S.B i *ᵥ U)).re * (star V ⬝ᵥ (S.B i *ᵥ V)).re| :=
          le_abs_self _
        _ = |(star U ⬝ᵥ (S.B i *ᵥ U)).re| * |(star V ⬝ᵥ (S.B i *ᵥ V)).re| :=
          abs_mul _ _
        _ ≤ _ := (mul_le_mul_of_nonneg_left (hVabs i) (abs_nonneg _)).trans_eq (mul_one _)
    _ ≤ a * nsq u := hb u
    _ = a := by rw [hu, mul_one]

omit [DecidableEq ι] in
/-- The spectral threshold bound, with no positive slack added to its ratio. -/
theorem exists_cut_exact [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (hP : H.PosSemidef) (hHs : ∀ s, (H - S.As s).PosSemidef)
    {c κ Ebd : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ) (hτ : tauR H < 1 - c)
    (hE : ∑ i, S.ν i * hs (H * S.B i - S.B i * H) ≤ Fintype.card d * Ebd) :
    ∃ t : ℝ, t ≤ 1 - c / 2 ∧ Nonempty (Below hH t) ∧
      S.energyP hH t + κ ≤ ((√Ebd / 2 + 2 * κ) / c) * cutMass hH t ∧
      ∀ u : Below hH t → ℂ, S.cutBias hH t u ≤ (1 - c / 2) * nsq u := by
  classical
  let profile : ℝ → d → Bool := fun t k => decide (Spec.ev hH k < t)
  let step : (d → Bool) → d → ℝ := fun p k => if p k then 1 else 0
  let cost (p : d → Bool) : ℝ :=
    (1 / 4 * (∑ i, S.ν i * ((∑ j, ∑ k, wt hH (S.B i) j k *
      |step p j - step p k|) / Fintype.card d)) + κ) /
        ((∑ k, step p k) / Fintype.card d)
  have hcost (t : ℝ) : cost (profile t) = (S.energyP hH t + κ) / cutMass hH t := by
    rw [S.energyP_eq, cutMass, card_Below]
    simp only [cost, step, profile, decide_eq_true_eq, chi]
  let good (t : ℝ) : Prop := t ≤ 1 - c / 2 ∧ Nonempty (Below hH t) ∧
    ∀ u : Below hH t → ℂ, S.cutBias hH t u ≤ (1 - c / 2) * nsq u
  obtain ⟨t, ⟨ht, hne, hbias⟩, hle⟩ :=
    exists_of_finite_profiles profile good cost ((√Ebd / 2 + 2 * κ) / c) (by
      intro δ hδ
      obtain ⟨t, ht, hne, hle, hab⟩ := S.exists_cut hH hP hHs hc hκ hδ hτ hE
      refine ⟨t, ⟨ht, hne, hab⟩, ?_⟩
      rw [hcost, div_le_iff₀ (cutMass_pos hH t hne)]
      exact hle)
  rw [hcost, div_le_iff₀ (cutMass_pos hH t hne)] at hle
  exact ⟨t, ht, hne, hle, hbias⟩

omit [DecidableEq ι] in
/-- The cut ratio in terms of the actual energy of the dual witness, as printed in
Section 3. -/
theorem exists_cut_actual_energy [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (hP : H.PosSemidef) (hHs : ∀ s, (H - S.As s).PosSemidef)
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ) (hτ : tauR H < 1 - c) :
    ∃ t : ℝ, t ≤ 1 - c / 2 ∧ Nonempty (Below hH t) ∧
      S.energyP hH t + κ ≤ ((√(S.energy (fun _ : Unit => H)) + 2 * κ) / c) *
        cutMass hH t ∧
      ∀ u : Below hH t → ℂ, S.cutBias hH t u ≤ (1 - c / 2) * nsq u := by
  have hD : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  have hEq : (∑ i, S.ν i * hs (H * S.B i - S.B i * H)) =
      Fintype.card d * (4 * S.energy (fun _ : Unit => H)) := by
    rw [S.energy_single_raw]
    field_simp [hD.ne']
  have hroot : √(4 * S.energy (fun _ : Unit => H)) / 2 = √(S.energy (fun _ : Unit => H)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg (2 : ℝ)),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simpa only [hroot] using S.exists_cut_exact hH hP hHs hc hκ hτ hEq.le

omit [DecidableEq ι] in
/-- The zero list certifies that the slack of a robust setup is nonnegative. -/
lemma Rob.slack_nonneg {A ε ζ : ℝ} (hR : S.Rob A ε ζ) : 0 ≤ ζ := by
  have h := hR.list 0 (fun _ => 0) (fun k => Fin.elim0 k) (by simp) (by
    simpa using (Matrix.PosSemidef.one : (1 : Matrix d d ℂ).PosSemidef))
  simpa [energy, lnormL, lhs] using h

omit [DecidableEq ι] in
/-- The nonnegative error floor follows directly from the averaged commutator bound. -/
lemma comm_error_nonneg {ε : ℝ}
    (hε : ∑ i, ∑ j, S.ν i * S.ν j *
      (hs (S.B i * S.B j - S.B j * S.B i) / Fintype.card d) ≤ ε) : 0 ≤ ε :=
  (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (S.ν_nonneg i) (S.ν_nonneg j))
      (div_nonneg (hs_nonneg _) (Nat.cast_nonneg _))).trans hε

/-- **Section 3, `eq:cut`.** A failure of the target POVM value yields a nonzero spectral
cut with the one-ratio bound and the required range uncertainty. The ratio inequality is
written after multiplication by the positive relative rank `p = cutMass hH t`. -/
theorem exists_cut_of_failure [Nonempty d] {ε ζ c : ℝ} (hc : 0 < c) (hε1 : ε ≤ 1)
    (hζ : 0 ≤ ζ)
    (hε : ∑ i, ∑ j, S.ν i * S.ν j *
      (hs (S.B i * S.B j - S.B j * S.B i) / Fintype.card d) ≤ ε)
    (hfailure : ∀ F, IsPOVM F → S.value F < 1 - c) :
    ∃ (H : Matrix d d ℂ) (hH : H.IsHermitian) (t : ℝ),
      t ≤ 1 - c / 2 ∧ Nonempty (Below hH t) ∧
      S.energyP hH t + (√ε + ζ) ≤
        (4 * (ε ^ (1 / 4 : ℝ) + ζ) / c) * cutMass hH t ∧
      ∀ u : Below hH t → ℂ, S.cutBias hH t u ≤ (1 - c / 2) * nsq u := by
  have hε0 := S.comm_error_nonneg hε
  obtain ⟨F, H, hF, _, hH, hP, _, hHs, htrace, hE⟩ := S.exists_witness hε
  obtain ⟨t, ht, hne, hcut, hbias⟩ := S.exists_cut_actual_energy hH hP hHs hc
    (add_nonneg (Real.sqrt_nonneg ε) hζ) (htrace.trans_lt (hfailure F hF))
  have hEH : S.energy (fun _ : Unit => H) ≤ √ε + ε / 2 := by
    have hD : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
    rw [S.energy_single_raw, div_le_iff₀ (by positivity)]
    calc _ ≤ (Fintype.card d : ℝ) * (4 * √ε + 2 * ε) := hE
      _ = _ := by ring
  refine ⟨H, hH, t, ht, hne, hcut.trans (mul_le_mul_of_nonneg_right ?_
    (cutMass_pos hH t hne).le), hbias⟩
  rw [show √(S.energy (fun _ : Unit => H)) + 2 * (√ε + ζ) =
    √(S.energy (fun _ : Unit => H)) + 2 * √ε + 2 * ζ by ring]
  exact eta_le_of_cut hε0 hε1 hζ hc hEH

/-- Under the raw failure and smallness hypotheses of Section 3, the spectral cut satisfies
the one-ratio bound. This form takes the short-list hypothesis `Rob` directly. -/
theorem exists_cut_of_small_failure [Nonempty d] {A ε ζ c : ℝ} (hA : 1 ≤ A) (hc : 0 < c)
    (hR : S.Rob A ε ζ) (hsmall : ε ^ (1 / 4 : ℝ) + ζ ≤ c ^ 2 / (2 ^ 32 * A ^ 4))
    (hfailure : ∀ F, IsPOVM F → S.value F < 1 - c) :
    c < 1 ∧ ∃ (H : Matrix d d ℂ) (hH : H.IsHermitian) (t : ℝ),
      t ≤ 1 - c / 2 ∧ Nonempty (Below hH t) ∧
      S.energyP hH t + (√ε + ζ) ≤
        (4 * (ε ^ (1 / 4 : ℝ) + ζ) / c) * cutMass hH t ∧
      ∀ u : Below hH t → ℂ, S.cutBias hH t u ≤ (1 - c / 2) * nsq u := by
  have hc1 : c < 1 := by
    have h := hfailure _ (halfPOVM_isPOVM (d := d) (fun _ => true))
    rw [S.halfPOVM_value] at h
    linarith
  have hζ0 := Rob.slack_nonneg S hR
  have hε0 := S.comm_error_nonneg hR.comm
  have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc1.le
  have hden : 1 ≤ 2 ^ 32 * A ^ 4 := by
    have hA4 : 1 ≤ A ^ 4 := one_le_pow₀ hA
    nlinarith
  have hεroot : ε ^ (1 / 4 : ℝ) ≤ 1 :=
    (le_add_of_nonneg_right hζ0).trans (hsmall.trans
      ((div_le_one (by positivity)).mpr (hc2.trans hden)))
  have hε1 := (Real.rpow_le_rpow_iff hε0 zero_le_one (by norm_num : 0 < (1 / 4 : ℝ))).mp
    (by simpa only [Real.one_rpow] using hεroot)
  exact ⟨hc1, S.exists_cut_of_failure hc hε1 hζ0 hR.comm hfailure⟩

end Setup

end Papers.LowTotalDegree.Joint
