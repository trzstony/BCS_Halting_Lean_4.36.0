module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Papers.LowTotalDegree.Comparison
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Lemma 3.2: grouping the pretty good measurement (`tensor-stability`, revised)

Source: revised `tensor-stability.tex`, Section 3, Lemma `lem:pgm` and its proof.

## Setting

An unnormalized ensemble is a family of positive matrices `σ_z` with sum `ω`. With
`R = ω^{-1/2}` on the support and `Π` the support projection, the pretty good measurement has
effects `H_z = R σ_z R + c_z (1 − Π)` for any completion weights `c_z ≥ 0` of sum one.

## Main results

* `pgm_isPOVM`, `pgm_success` — the effects form a POVM, and its success
  `∑_z tr(H_z σ_z)` equals `∑_z tr(R σ_z R σ_z)`.
* `pgm_sq_le` — **Barnum–Knill**: for every POVM `N`, `(∑_z tr(N_z σ_z))² ≤ tr(ω) ∑_z tr(H_z σ_z)`.
* `pgm_error_le` — hence the PGM error is at most twice the error of any POVM `N`:
  `w − p_pgm ≤ 2 (w − p_N)` with `w = tr ω`.
* `pgm_group` — grouping commutes with the construction.
* `pgm_lemma` — **Lemma 3.2**: averaged over an independent query `s` with weights `q_s`, the
  grouped PGM has mean error at most `2u`, and, if distinct labels differ with probability
  at least `Δ > 0`, the whole-label error is at most `2u/Δ`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.PGM

open Matrix Finset Comparison
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Functional calculus helpers -/

/-- `t^{1/4}`. -/
noncomputable def fS (t : ℝ) : ℝ := Real.sqrt (Real.sqrt t)
/-- `t^{-1/4}` on the support. -/
noncomputable def fT (t : ℝ) : ℝ := if t = 0 then 0 else (Real.sqrt (Real.sqrt t))⁻¹
/-- `t^{-1/2}` on the support. -/
noncomputable def fR (t : ℝ) : ℝ := if t = 0 then 0 else (Real.sqrt t)⁻¹
/-- The support indicator. -/
noncomputable def fP (t : ℝ) : ℝ := if t = 0 then 0 else 1

lemma spec_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {t : ℝ} (ht : t ∈ spectrum ℝ A) :
    0 ≤ t := by
  have hmem : t ∈ Set.range hA.isHermitian.eigenvalues := by
    rwa [← hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  obtain ⟨i, rfl⟩ := hmem
  exact hA.eigenvalues_nonneg i

lemma cfc_mul' (A : Matrix ι ι ℂ) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun t => f t * g t) A :=
  (cfc_mul f g A ((A.finite_real_spectrum).continuousOn _)
    ((A.finite_real_spectrum).continuousOn _)).symm

lemma cfc_eqOn {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {f g : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → f t = g t) : cfc f A = cfc g A :=
  cfc_congr fun t ht => h t (spec_nonneg hA ht)

lemma cfc_herm (A : Matrix ι ι ℂ) (f : ℝ → ℝ) : (cfc f A).IsHermitian :=
  cfc_predicate (p := IsSelfAdjoint) f A

lemma cfc_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : cfc (fun t : ℝ => t) A = A :=
  cfc_id' ℝ A hA.isHermitian.isSelfAdjoint

lemma cfc_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun t => f t * t) A := by
  nth_rewrite 2 [← cfc_self hA]; exact cfc_mul' A f _

lemma self_mul_cfc {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun t => t * f t) A := by
  nth_rewrite 1 [← cfc_self hA]; exact cfc_mul' A _ f

lemma cfc_one' {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : cfc (fun _ : ℝ => (1 : ℝ)) A = 1 := by
  simpa using cfc_const (p := IsSelfAdjoint) (1 : ℝ) A hA.isHermitian

lemma fS_mul_fT {t : ℝ} (ht : 0 ≤ t) : fS t * fT t = fP t := by
  unfold fS fT fP
  split_ifs with h0
  · simp
  · have : Real.sqrt (Real.sqrt t) ≠ 0 := by
      have := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne ht (Ne.symm h0)))
      exact this.ne'
    field_simp

/-! ### The ensemble -/

variable {Z : Type*} [Fintype Z]

/-- A POVM on `Z`. -/
def IsPOVM' (N : Z → Matrix ι ι ℂ) : Prop := (∀ z, (N z).PosSemidef) ∧ ∑ z, N z = 1

/-- The pretty good measurement with completion weights `c`. -/
noncomputable def pgm (σ : Z → Matrix ι ι ℂ) (c : Z → ℝ) (z : Z) : Matrix ι ι ℂ :=
  cfc fR (∑ y, σ y) * σ z * cfc fR (∑ y, σ y) +
    ((c z : ℝ) : ℂ) • (1 - cfc fP (∑ y, σ y))

section Core

variable {σ : Z → Matrix ι ι ℂ} (hσ : ∀ z, (σ z).PosSemidef)
include hσ

omit [Fintype ι] [DecidableEq ι] in
lemma omega_psd : (∑ y, σ y).PosSemidef := posSemidef_sum _ fun y _ => hσ y

/-- `R ω R = Π`. -/
lemma R_omega_R : cfc fR (∑ y, σ y) * (∑ y, σ y) * cfc fR (∑ y, σ y) = cfc fP (∑ y, σ y) := by
  have hω := omega_psd hσ
  rw [cfc_mul_self hω, cfc_mul']
  refine cfc_eqOn hω fun t ht => ?_
  unfold fR fP
  split_ifs with h0
  · simp
  · have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne ht (Ne.symm h0))).ne'
    field_simp
    rw [Real.sq_sqrt ht]

/-- `ω (1 − Π) = 0`. -/
lemma omega_kernel : (∑ y, σ y) * (1 - cfc fP (∑ y, σ y)) = 0 := by
  have hω := omega_psd hσ
  rw [Matrix.mul_sub, Matrix.mul_one, self_mul_cfc hω]
  nth_rewrite 1 [← cfc_self hω]
  rw [← cfc_sub _ _ _ (((∑ y, σ y).finite_real_spectrum).continuousOn _)
    (((∑ y, σ y).finite_real_spectrum).continuousOn _)]
  rw [show (0 : Matrix ι ι ℂ) = cfc (fun _ : ℝ => (0 : ℝ)) (∑ y, σ y) by simp]
  refine cfc_eqOn hω fun t _ => ?_
  unfold fP; split_ifs with h <;> simp [h]

/-- Each `σ_z` vanishes off the support: `σ_z (1 − Π) = 0`. -/
lemma sigma_kernel (z : Z) : σ z * (1 - cfc fP (∑ y, σ y)) = 0 := by
  classical
  have hω := omega_psd hσ
  obtain ⟨P, hPdef⟩ : ∃ P, P = 1 - cfc fP (∑ y, σ y) := ⟨_, rfl⟩
  rw [← hPdef]
  have hPh : Pᴴ = P := by
    rw [hPdef, conjTranspose_sub, conjTranspose_one, (cfc_herm _ fP).eq]
  -- `Pᴴ σ_z P ⪯ Pᴴ ω P = 0`
  have hle : σ z ≤ ∑ y, σ y := by
    rw [← add_sum_erase _ _ (mem_univ z)]
    exact le_add_of_nonneg_right (posSemidef_sum _ fun y _ => hσ y).nonneg
  have h0 : Pᴴ * (∑ y, σ y) * P = 0 := by
    rw [Matrix.mul_assoc, hPdef, omega_kernel hσ, Matrix.mul_zero]
  have hle' : Pᴴ * σ z * P ≤ Pᴴ * (∑ y, σ y) * P := by
    rw [← sub_nonneg] at hle ⊢
    have := (Matrix.nonneg_iff_posSemidef.mp hle).conjTranspose_mul_mul_same P
    rw [Matrix.mul_sub, Matrix.sub_mul] at this
    exact this.nonneg
  rw [h0] at hle'
  have hge : 0 ≤ Pᴴ * σ z * P := ((hσ z).conjTranspose_mul_mul_same P).nonneg
  have heq : Pᴴ * σ z * P = 0 := le_antisymm hle' hge
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hσ z).nonneg
  rw [star_eq_conjTranspose] at hC
  have hCP : C * P = 0 := by
    rw [hC] at heq
    have : (C * P)ᴴ * (C * P) = 0 := by
      rw [conjTranspose_mul]; simpa only [Matrix.mul_assoc] using heq
    exact Matrix.conjTranspose_mul_self_eq_zero.mp this
  rw [hC, Matrix.mul_assoc, hCP, Matrix.mul_zero]

/-- `σ_z Π = σ_z`. -/
lemma sigma_supp (z : Z) : σ z * cfc fP (∑ y, σ y) = σ z := by
  have := sigma_kernel hσ z
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
  exact this.symm

/-- `Π σ_z = σ_z`. -/
lemma supp_sigma (z : Z) : cfc fP (∑ y, σ y) * σ z = σ z := by
  have h := congrArg conjTranspose (sigma_supp hσ z)
  rwa [conjTranspose_mul, (cfc_herm _ fP).eq, (hσ z).isHermitian.eq] at h

end Core

section Main

variable {σ : Z → Matrix ι ι ℂ} (hσ : ∀ z, (σ z).PosSemidef)
include hσ

local notation "ω" => ∑ y, σ y

lemma ST_eq : cfc fS ω * cfc fT ω = cfc fP ω := by
  rw [cfc_mul']; exact cfc_eqOn (omega_psd hσ) fun t ht => fS_mul_fT ht

lemma TS_eq : cfc fT ω * cfc fS ω = cfc fP ω := by
  rw [cfc_mul']; exact cfc_eqOn (omega_psd hσ) fun t ht => by rw [mul_comm]; exact fS_mul_fT ht

lemma TT_eq : cfc fT ω * cfc fT ω = cfc fR ω := by
  rw [cfc_mul']
  refine cfc_eqOn (omega_psd hσ) fun t ht => ?_
  unfold fT fR
  split_ifs with h0
  · simp
  · rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg t)]

lemma SS_sq : (cfc fS ω * cfc fS ω) * (cfc fS ω * cfc fS ω) = ω := by
  rw [cfc_mul', cfc_mul']
  conv_rhs => rw [← cfc_self (omega_psd hσ)]
  refine cfc_eqOn (omega_psd hσ) fun t ht => ?_
  unfold fS
  rw [Real.mul_self_sqrt (Real.sqrt_nonneg t), Real.mul_self_sqrt ht]

/-- **Barnum–Knill.** For every POVM `N`, `(∑_z tr(N_z σ_z))² ≤ tr ω · ∑_z tr(R σ_z R σ_z)`. -/
theorem pgm_sq_le {N : Z → Matrix ι ι ℂ} (hN : IsPOVM' N) :
    (∑ z, (N z * σ z).trace.re) ^ 2 ≤
      (ω).trace.re * ∑ z, (cfc fR ω * σ z * cfc fR ω * σ z).trace.re := by
  set S := cfc fS ω
  set T := cfc fT ω
  have hSh : Sᴴ = S := (cfc_herm _ fS).eq
  have hTh : Tᴴ = T := (cfc_herm _ fT).eq
  set A : Z → Matrix ι ι ℂ := fun z => S * N z * S with hA
  set B : Z → Matrix ι ι ℂ := fun z => T * σ z * T with hB
  have hApsd : ∀ z, (A z).PosSemidef := fun z => by
    simpa only [hSh] using (hN.1 z).mul_mul_conjTranspose_same S
  have hBpsd : ∀ z, (B z).PosSemidef := fun z => by
    simpa only [hTh] using (hσ z).mul_mul_conjTranspose_same T
  -- `tr(N_z σ_z) = tr(A_z B_z)`
  have hNB : ∀ z, (N z * σ z).trace = (A z * B z).trace := by
    intro z
    have h1 : σ z = S * T * σ z * (T * S) := by
      rw [ST_eq hσ, TS_eq hσ, supp_sigma hσ, sigma_supp hσ]
    have : (A z * B z).trace = (N z * (S * T * σ z * (T * S))).trace := by
      simp only [hA, hB, Matrix.mul_assoc]
      rw [trace_mul_comm S]
      simp only [Matrix.mul_assoc]
    rw [this, ← h1]
  -- the two norms
  have hAnorm : ∑ z, (A z * A z).trace.re ≤ (ω).trace.re := by
    have hsum : ∑ z, A z = S * S := by
      simp only [hA, ← Finset.sum_mul, ← Finset.mul_sum, hN.2, Matrix.mul_one]
    have hω : (ω).trace.re = ((∑ z, A z) * (∑ z, A z)).trace.re := by
      rw [hsum, SS_sq hσ]
    rw [hω, Finset.sum_mul, trace_sum, Complex.re_sum]
    refine sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum, trace_sum, Complex.re_sum]
    exact single_le_sum (f := fun y => (A z * A y).trace.re)
      (fun y _ => re_trace_mul_nonneg (hApsd z) (hApsd y)) (mem_univ z)
  have hBnorm : ∑ z, (B z * B z).trace.re =
      ∑ z, (cfc fR ω * σ z * cfc fR ω * σ z).trace.re := by
    refine sum_congr rfl fun z _ => ?_
    congr 1
    calc (B z * B z).trace = (T * (σ z * T * T * σ z * T)).trace := by
          simp only [hB, Matrix.mul_assoc]
      _ = ((σ z * T * T * σ z) * (T * T)).trace := by
          rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (cfc fR ω * σ z * cfc fR ω * σ z).trace := by
          rw [trace_mul_comm, ← TT_eq hσ]; simp only [Matrix.mul_assoc]; rfl
  -- Cauchy–Schwarz on the Hilbert–Schmidt vectors
  have hcs := re_inner_le_norm (𝕜 := ℂ) (vecList A) (vecList B)
  have hinner : RCLike.re (inner ℂ (vecList A) (vecList B)) = ∑ z, (N z * σ z).trace.re := by
    rw [inner_vecList, map_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [(hApsd z).isHermitian.eq, hNB]; rfl
  have hnA : ‖vecList A‖ ^ 2 = ∑ z, (A z * A z).trace.re := by
    rw [@norm_sq_eq_re_inner ℂ, inner_vecList, map_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [(hApsd z).isHermitian.eq]; rfl
  have hnB : ‖vecList B‖ ^ 2 = ∑ z, (B z * B z).trace.re := by
    rw [@norm_sq_eq_re_inner ℂ, inner_vecList, map_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [(hBpsd z).isHermitian.eq]; rfl
  have hp0 : 0 ≤ ∑ z, (N z * σ z).trace.re :=
    sum_nonneg fun z _ => re_trace_mul_nonneg (hN.1 z) (hσ z)
  rw [hinner] at hcs
  have := pow_le_pow_left₀ hp0 hcs 2
  rw [mul_pow, hnA, hnB, hBnorm] at this
  calc (∑ z, (N z * σ z).trace.re) ^ 2 ≤ _ := this
    _ ≤ (ω).trace.re * ∑ z, (cfc fR ω * σ z * cfc fR ω * σ z).trace.re := by
        gcongr
        rw [← hBnorm, ← hnB]; positivity

end Main

section Consequences

variable {σ : Z → Matrix ι ι ℂ} (hσ : ∀ z, (σ z).PosSemidef)
include hσ

lemma one_sub_supp_psd : (1 - cfc fP (∑ y, σ y)).PosSemidef := by
  have hω := omega_psd hσ
  rw [← cfc_one' hω, ← cfc_sub _ _ _ (((∑ y, σ y).finite_real_spectrum).continuousOn _)
    (((∑ y, σ y).finite_real_spectrum).continuousOn _)]
  refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun t _ => ?_)
  unfold fP; split_ifs <;> norm_num

/-- The pretty good measurement is a POVM. -/
theorem pgm_isPOVM {c : Z → ℝ} (hc : ∀ z, 0 ≤ c z) (hc1 : ∑ z, c z = 1) :
    IsPOVM' (pgm σ c) := by
  have hRh : (cfc fR (∑ y, σ y))ᴴ = cfc fR (∑ y, σ y) := (cfc_herm _ fR).eq
  refine ⟨fun z => ?_, ?_⟩
  · refine PosSemidef.add ?_ ((one_sub_supp_psd hσ).smul (Complex.zero_le_real.mpr (hc z)))
    simpa only [hRh] using (hσ z).mul_mul_conjTranspose_same (cfc fR (∑ y, σ y))
  · simp only [pgm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_smul,
      ← Complex.ofReal_sum, hc1, Complex.ofReal_one, one_smul, R_omega_R hσ, add_sub_cancel]

/-- The success of the pretty good measurement is `∑_z tr(R σ_z R σ_z)`. -/
theorem pgm_success (c : Z → ℝ) :
    ∑ z, (pgm σ c z * σ z).trace.re =
      ∑ z, (cfc fR (∑ y, σ y) * σ z * cfc fR (∑ y, σ y) * σ z).trace.re := by
  refine sum_congr rfl fun z _ => ?_
  have h0 : (1 - cfc fP (∑ y, σ y)) * σ z = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, supp_sigma hσ, sub_self]
  rw [pgm, Matrix.add_mul, Matrix.smul_mul, h0, smul_zero, add_zero]

lemma trace_mul_le_trace {N : Z → Matrix ι ι ℂ} (hN : IsPOVM' N) (z : Z) :
    (N z * σ z).trace.re ≤ (σ z).trace.re := by
  classical
  have h1 : 1 - N z = ∑ y ∈ univ.erase z, N y := by
    rw [← hN.2, ← add_sum_erase _ _ (mem_univ z), add_sub_cancel_left]
  have hpsd : (1 - N z).PosSemidef := by rw [h1]; exact posSemidef_sum _ fun y _ => hN.1 y
  have := re_trace_mul_nonneg hpsd (hσ z)
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at this
  linarith

/-- **The PGM error is at most twice that of any POVM**: `w − p_pgm ≤ 2(w − p_N)`. -/
theorem pgm_error_le {N : Z → Matrix ι ι ℂ} (hN : IsPOVM' N) (c : Z → ℝ) :
    (∑ y, σ y).trace.re - ∑ z, (pgm σ c z * σ z).trace.re ≤
      2 * ((∑ y, σ y).trace.re - ∑ z, (N z * σ z).trace.re) := by
  rw [pgm_success hσ]
  have hsq := pgm_sq_le hσ hN
  set w := (∑ y, σ y).trace.re
  set pN := ∑ z, (N z * σ z).trace.re
  set pg := ∑ z, (cfc fR (∑ y, σ y) * σ z * cfc fR (∑ y, σ y) * σ z).trace.re
  have hpN0 : 0 ≤ pN := sum_nonneg fun z _ => re_trace_mul_nonneg (hN.1 z) (hσ z)
  have hpNw : pN ≤ w := by
    have : w = ∑ z, (σ z).trace.re := by simp only [w, trace_sum, Complex.re_sum]
    rw [this]; exact sum_le_sum fun z _ => trace_mul_le_trace hσ hN z
  have hRh : (cfc fR (∑ y, σ y))ᴴ = cfc fR (∑ y, σ y) := (cfc_herm _ fR).eq
  have hpg0 : 0 ≤ pg := sum_nonneg fun z _ => by
    have h := ((hσ z).mul_mul_conjTranspose_same (cfc fR (∑ y, σ y)))
    rw [hRh] at h
    exact re_trace_mul_nonneg h (hσ z)
  rcases (le_trans hpN0 hpNw).lt_or_eq with hw | hw
  · nlinarith [sq_nonneg (w - pN)]
  · rw [← hw] at hpNw hsq ⊢
    nlinarith

end Consequences

/-- **Grouping commutes with the construction.** For `f : Z → Y`, summing the PGM effects over a
fiber of `f` gives the PGM of the grouped ensemble, with grouped completion weights. -/
theorem pgm_group {Y : Type*} [Fintype Y] [DecidableEq Y]
    (σ : Z → Matrix ι ι ℂ) (c : Z → ℝ) (f : Z → Y) (y : Y) :
    ∑ z ∈ univ.filter (fun z => f z = y), pgm σ c z =
      pgm (fun y' => ∑ z ∈ univ.filter (fun z => f z = y'), σ z)
        (fun y' => ∑ z ∈ univ.filter (fun z => f z = y'), c z) y := by
  have hω : ∑ y', ∑ z ∈ univ.filter (fun z => f z = y'), σ z = ∑ z, σ z :=
    Finset.sum_fiberwise _ _ _
  simp only [pgm, hω, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_smul, Complex.ofReal_sum]

section Lemma

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Grouped error as off-diagonal mass: for a POVM `H` on `Z`,
`w − ∑_y tr(H^f_y σ^f_y) = ∑_{z',z} [f z ≠ f z'] tr(H_{z'} σ_z)`. -/
lemma grouped_error_eq (σ H : Z → Matrix ι ι ℂ) (hH : ∑ z, H z = 1) (f : Z → Y) :
    (∑ y, σ y).trace.re - ∑ y', ((∑ z ∈ univ.filter (fun z => f z = y'), H z) *
      (∑ z ∈ univ.filter (fun z => f z = y'), σ z)).trace.re =
    ∑ z', ∑ z, if f z = f z' then 0 else (H z' * σ z).trace.re := by
  classical
  have hw : (∑ y, σ y).trace.re = ∑ z', ∑ z, (H z' * σ z).trace.re := by
    rw [Finset.sum_comm, trace_sum, Complex.re_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hH, Matrix.one_mul]
  have hg : ∀ y', ((∑ z ∈ univ.filter (fun z => f z = y'), H z) *
      (∑ z ∈ univ.filter (fun z => f z = y'), σ z)).trace.re =
      ∑ z', ∑ z, if f z' = y' ∧ f z = y' then (H z' * σ z).trace.re else 0 := by
    intro y'
    rw [Finset.sum_mul_sum, trace_sum, Complex.re_sum, Finset.sum_filter]
    refine sum_congr rfl fun z' _ => ?_
    rw [trace_sum, Complex.re_sum, Finset.sum_filter]
    split_ifs with h1
    · exact sum_congr rfl fun z _ => by split_ifs <;> simp_all
    · simp [h1]
  simp only [hg]
  rw [Finset.sum_comm]
  rw [hw, ← sum_sub_distrib]
  refine sum_congr rfl fun z' _ => ?_
  rw [Finset.sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (f z')]
  · by_cases h : f z = f z' <;> simp [h]
  · intro y _ hy; simp [Ne.symm hy]
  · simp

/-- **Lemma 3.2.** Let `σ_z ⪰ 0` be an ensemble on labels `Z` and `H` its pretty good
measurement. Draw a query `s` with weights `q_s ≥ 0`, independent of the ensemble; the value
`f_s(z)` of label `z` is predicted by a POVM `N_s` with error `u_s`. Then the grouped PGM `f_s(H)`
has mean error at most `2 ∑ q_s u_s`; and if distinct labels have different values with
probability at least `Δ > 0`, then `H` predicts the whole label with error at most
`2 ∑ q_s u_s / Δ`. -/
theorem pgm_lemma {Q : Type*} [Fintype Q] {σ : Z → Matrix ι ι ℂ} (hσ : ∀ z, (σ z).PosSemidef)
    {c : Z → ℝ} (hc : ∀ z, 0 ≤ c z) (hc1 : ∑ z, c z = 1) (q : Q → ℝ) (hq : ∀ s, 0 ≤ q s)
    (f : Q → Z → Y) (N : Q → Y → Matrix ι ι ℂ) (hN : ∀ s, IsPOVM' (N s)) :
    (∑ s, q s * ((∑ y, σ y).trace.re - ∑ y', ((∑ z ∈ univ.filter (fun z => f s z = y'),
        pgm σ c z) * (∑ z ∈ univ.filter (fun z => f s z = y'), σ z)).trace.re)) ≤
      2 * ∑ s, q s * ((∑ y, σ y).trace.re - ∑ y', (N s y' *
        (∑ z ∈ univ.filter (fun z => f s z = y'), σ z)).trace.re) ∧
    ∀ Δ : ℝ, 0 < Δ → (∀ z z', z ≠ z' → Δ ≤ ∑ s, q s * (if f s z = f s z' then 0 else 1)) →
      (∑ y, σ y).trace.re - ∑ z, (pgm σ c z * σ z).trace.re ≤
        2 * (∑ s, q s * ((∑ y, σ y).trace.re - ∑ y', (N s y' *
          (∑ z ∈ univ.filter (fun z => f s z = y'), σ z)).trace.re)) / Δ := by
  classical
  have hP := pgm_isPOVM hσ hc hc1
  -- each query
  have hquery : ∀ s, (∑ y, σ y).trace.re - ∑ y', ((∑ z ∈ univ.filter (fun z => f s z = y'),
      pgm σ c z) * (∑ z ∈ univ.filter (fun z => f s z = y'), σ z)).trace.re ≤
      2 * ((∑ y, σ y).trace.re - ∑ y', (N s y' *
        (∑ z ∈ univ.filter (fun z => f s z = y'), σ z)).trace.re) := by
    intro s
    set σg : Y → Matrix ι ι ℂ := fun y' => ∑ z ∈ univ.filter (fun z => f s z = y'), σ z
    have hσg : ∀ y', (σg y').PosSemidef := fun y' => posSemidef_sum _ fun z _ => hσ z
    have hω : ∑ y', σg y' = ∑ z, σ z := Finset.sum_fiberwise _ _ _
    have := pgm_error_le hσg (hN s) (fun y' => ∑ z ∈ univ.filter (fun z => f s z = y'), c z)
    rw [hω] at this
    simp only [pgm_group σ c (f s)]
    exact this
  refine ⟨?_, fun Δ hΔ hsep => ?_⟩
  · rw [Finset.mul_sum]
    exact sum_le_sum fun s _ => by
      have := mul_le_mul_of_nonneg_left (hquery s) (hq s); linarith
  · set t : Z → Z → ℝ := fun z' z => (pgm σ c z' * σ z).trace.re
    have ht0 : ∀ z' z, 0 ≤ t z' z := fun z' z => re_trace_mul_nonneg (hP.1 z') (hσ z)
    -- whole-label error as off-diagonal mass
    have hE : (∑ y, σ y).trace.re - ∑ z, (pgm σ c z * σ z).trace.re =
        ∑ z', ∑ z, if z = z' then 0 else t z' z := by
      have hw : (∑ y, σ y).trace.re = ∑ z', ∑ z, t z' z := by
        rw [Finset.sum_comm, trace_sum, Complex.re_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hP.2, Matrix.one_mul]
      rw [hw, ← sum_sub_distrib]
      refine sum_congr rfl fun z' _ => ?_
      rw [sub_eq_iff_eq_add, ← Finset.add_sum_erase _ (fun z => t z' z) (mem_univ z'),
        ← Finset.add_sum_erase _ (fun z => if z = z' then 0 else t z' z) (mem_univ z')]
      simp only [ite_true, zero_add]
      rw [add_comm]
      congr 1
      exact sum_congr rfl fun z hz => by
        simp [Finset.ne_of_mem_erase hz]
    have hmean : Δ * (∑ z', ∑ z, if z = z' then 0 else t z' z) ≤
        ∑ s, q s * ((∑ y, σ y).trace.re - ∑ y', ((∑ z ∈ univ.filter (fun z => f s z = y'),
          pgm σ c z) * (∑ z ∈ univ.filter (fun z => f s z = y'), σ z)).trace.re) := by
      have hg : ∀ s, (∑ y, σ y).trace.re - ∑ y', ((∑ z ∈ univ.filter (fun z => f s z = y'),
          pgm σ c z) * (∑ z ∈ univ.filter (fun z => f s z = y'), σ z)).trace.re =
          ∑ z', ∑ z, if f s z = f s z' then 0 else t z' z :=
        fun s => grouped_error_eq σ (pgm σ c) hP.2 (f s)
      refine le_of_le_of_eq ?_ (Finset.sum_congr rfl fun s _ => by rw [hg s]).symm
      have hswap : (∑ s, q s * ∑ z', ∑ z, if f s z = f s z' then 0 else t z' z) =
          ∑ z', ∑ z, ∑ s, q s * (if f s z = f s z' then 0 else t z' z) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun z' _ => Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      refine sum_le_sum fun z' _ => ?_
      rw [Finset.mul_sum]
      refine sum_le_sum fun z _ => ?_
      by_cases hz : z = z'
      · simp [hz]
      · simp only [hz, ite_false]
        calc Δ * t z' z ≤ (∑ s, q s * (if f s z = f s z' then 0 else 1)) * t z' z :=
              mul_le_mul_of_nonneg_right (hsep z z' hz) (ht0 z' z)
          _ = ∑ s, q s * (if f s z = f s z' then 0 else t z' z) := by
              rw [Finset.sum_mul]
              exact sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [hE, le_div_iff₀ hΔ]
    refine (mul_comm _ _).le.trans (hmean.trans ?_)
    rw [Finset.mul_sum]
    exact sum_le_sum fun s _ => by
      have := mul_le_mul_of_nonneg_left (hquery s) (hq s); linarith

end Lemma

end Papers.LowTotalDegree.PGM
