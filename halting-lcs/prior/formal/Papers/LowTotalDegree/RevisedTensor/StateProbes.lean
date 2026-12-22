module

public import Papers.LowTotalDegree.RevisedTensor.ListToCovariance
import Mathlib.Tactic

/-! State-relative coefficient tests, including zero probes. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N I : Type*} [Fintype N] [Fintype I]

/-- The homogeneous probe divided by its two state weights.
Zero vectors contribute the zero functional. -/
noncomputable def stateProbe (e : I → Matrix N N ℂ) (ρ : Matrix N N ℂ)
    (z : (N → ℂ) × (N → ℂ)) : Matrix I I ℂ →L[ℝ] ℝ :=
  (realForm ρ z.1 z.1 * realForm ρ z.2 z.2)⁻¹ • coefficientProbe (operatorProbe e z.1 z.2)

theorem stateProbe_apply (e : I → Matrix N N ℂ) (ρ : Matrix N N ℂ)
    (v w : N → ℂ) (T : Matrix I I ℂ) :
    stateProbe e ρ (v,w) T =
      coefficientProbe (operatorProbe e v w) T / (realForm ρ v v * realForm ρ w w) := by
  simp only [stateProbe, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem stateProbe_of_probe_bound {J : Type*} [Fintype J]
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    {ρ : Matrix N N ℂ} (hρ : ρ.PosSemidef)
    (W : J → Matrix N N ℂ) {c : ℝ} (hc : 0 ≤ c) (h : ListProbeBound ρ W c)
    (z : (N → ℂ) × (N → ℂ)) : stateProbe e ρ z (listGram e W) ≤ c := by
  rcases z with ⟨v,w⟩
  rw [stateProbe_apply, listGram_probe e he hexp]
  have hn := mul_nonneg (realForm_psd_nonneg hρ v) (realForm_psd_nonneg hρ w)
  rcases hn.eq_or_lt with hzero | hpos
  · simpa only [← hzero, div_zero] using hc
  · apply (div_le_iff₀ hpos).mpr
    rw [← mul_assoc]
    exact h v w

omit [Fintype I] in
theorem operatorProbe_entry [DecidableEq N] (e : I → Matrix N N ℂ) (i j : N) :
    operatorProbe e (Pi.single i 1) (Pi.single j 1) = fun a => e a i j := by
  funext a
  have he : star (Pi.single i 1 : N → ℂ) = Pi.single i 1 := by
    ext b
    by_cases h : b = i <;> simp [h]
  simp only [operatorProbe, he, single_dotProduct, one_mul, Matrix.mulVec_single_one,
    Matrix.col_apply]

theorem entry_probe_state [DecidableEq N] (ρ : Matrix N N ℂ) (i : N) :
    realForm ρ (Pi.single i 1) (Pi.single i 1) = (ρ i i).re := by
  have he : star (Pi.single i 1 : N → ℂ) = Pi.single i 1 := by
    ext b
    by_cases h : b = i <;> simp [h]
  simp only [realForm, he, single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply]

theorem stateProbe_trace_cap [DecidableEq I] (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    {ρ : Matrix N N ℂ} (hρ : ρ.PosDef) (ht : ρ.trace.re = 1)
    {T : Matrix I I ℂ} (hT : T ∈ testCovariances (stateProbe e ρ)) :
    T.trace.re ≤ 1 := by
  classical
  have h₁ (i j : N) : coefficientProbe (fun a => e a i j) T ≤ (ρ i i).re * (ρ j j).re := by
    have hh := hT.2 (Pi.single i 1, Pi.single j 1)
    rw [stateProbe_apply, operatorProbe_entry, entry_probe_state, entry_probe_state] at hh
    have hpos (i : N) : 0 < (ρ i i).re := (Complex.pos_iff.mp (hρ.diag_pos (i := i))).1
    simpa only [one_mul] using (div_le_iff₀ (mul_pos (hpos i) (hpos j))).mp hh
  have he := coefficientProbe_trace_sum (fun k : N × N => fun a => e a k.1 k.2)
    (hermitian_basis_entry_probes e he ho) T
  rw [← he, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, (ρ i i).re * (ρ j j).re :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => h₁ i j
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.re_sum]
      change ρ.trace.re * ρ.trace.re = 1
      rw [ht, one_mul]

theorem stateProbe_compact [DecidableEq I] (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    {ρ : Matrix N N ℂ} (hρ : ρ.PosDef) (ht : ρ.trace.re = 1) :
    IsCompact (testCovariances (stateProbe e ρ)) :=
  (realCovariance_trace_compact 1).of_isClosed_subset (testCovariances_closed _)
    fun _ hT => ⟨hT.1, stateProbe_trace_cap e he ho hρ ht hT⟩


omit [Fintype I] in
theorem exists_state_floor [DecidableEq N] {ρ : Matrix N N ℂ}
    (hρ : ρ.PosDef) (ht : ρ.trace.re = 1) :
    ∃ lam : ℝ, 0 < lam ∧ (ρ - (lam : ℂ) • (1 : Matrix N N ℂ)).PosSemidef ∧
      (Fintype.card N : ℝ) * lam ≤ 1 := by
  have hne : (univ : Finset N).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    simp only [Matrix.trace, Matrix.diag_apply, hn, sum_empty, Complex.zero_re] at ht
    norm_num at ht
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image univ (fun j => hρ.isHermitian.eigenvalues j) hne
  let lam := hρ.isHermitian.eigenvalues k
  let U := hρ.isHermitian.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) U
  have hspec : ρ = F (diagonal fun j => (hρ.isHermitian.eigenvalues j : ℂ)) :=
    hρ.isHermitian.spectral_theorem
  have hdiag : ((diagonal fun j => (hρ.isHermitian.eigenvalues j : ℂ)) -
      (lam : ℂ) • (1 : Matrix N N ℂ)).PosSemidef := by
    have he : (lam : ℂ) • (1 : Matrix N N ℂ) = diagonal (fun _ => (lam : ℂ)) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
      congr 1
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    rw [he, Matrix.diagonal_sub (fun j => (hρ.isHermitian.eigenvalues j : ℂ))
      (fun _ => (lam : ℂ)), Matrix.posSemidef_diagonal_iff]
    intro i
    rw [← Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.mpr (hk i (mem_univ i))
  have hfloor : (ρ - (lam : ℂ) • (1 : Matrix N N ℂ)).PosSemidef := by
    have he : F ((diagonal fun j => (hρ.isHermitian.eigenvalues j : ℂ)) -
        (lam : ℂ) • (1 : Matrix N N ℂ)) = ρ - (lam : ℂ) • 1 := by
      rw [map_sub, map_smul, map_one, ← hspec]
    rw [← he]
    simpa only [F, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hdiag.mul_mul_conjTranspose_same (U : Matrix N N ℂ)
  have hh := (Complex.nonneg_iff.mp hfloor.trace_nonneg).1
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    mul_zero, sub_zero, ht] at hh
  exact ⟨lam, hρ.eigenvalues_pos k, hfloor, by linarith⟩

theorem stateProbe_identity_cap [DecidableEq I] [DecidableEq N]
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    {ρ : Matrix N N ℂ} {lam : ℝ} (hl : 0 < lam)
    (hfloor : (ρ - (lam : ℂ) • (1 : Matrix N N ℂ)).PosSemidef)
    (z : (N → ℂ) × (N → ℂ)) : lam ^ 2 * stateProbe e ρ z 1 ≤ 1 := by
  rcases z with ⟨v,w⟩
  have hId (v : N → ℂ) : realForm (1 : Matrix N N ℂ) v v = ∑ i, Complex.normSq (v i) := by
    simp only [realForm, Matrix.one_mulVec, dotProduct, Pi.star_apply,
      Complex.star_def, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hcap (u : N → ℂ) : lam * ∑ i, Complex.normSq (u i) ≤ realForm ρ u u := by
    simpa only [realForm_matrix_smul, hId] using realForm_cap hfloor u
  have hnon (u : N → ℂ) : 0 ≤ lam * ∑ i, Complex.normSq (u i) :=
    mul_nonneg hl.le (sum_nonneg fun i _ => Complex.normSq_nonneg _)
  have hh := mul_le_mul (hcap v) (hcap w) (hnon w) ((hnon v).trans (hcap v))
  rw [stateProbe_apply, coefficientProbe_one]
  change _ * ((∑ i, Complex.normSq (star v ⬝ᵥ (e i *ᵥ w))) / _) ≤ _
  rw [hermitian_basis_product_probe e he hexp]
  have hn := mul_nonneg ((hnon v).trans (hcap v)) ((hnon w).trans (hcap w))
  rcases hn.eq_or_lt with hz | hp
  · simp [← hz]
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    convert hh using 1 <;> ring


theorem covarianceMarginal_trace [DecidableEq I] (e : I → Matrix N N ℂ)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0) (P : Matrix I I ℂ) :
    (covarianceMarginal e P).trace = P.trace := by
  simp only [covarianceMarginal, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    ho, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rfl

theorem hermitian_basis_card [DecidableEq I] (e : I → Matrix N N ℂ)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X) :
    (Fintype.card I : ℝ) = (Fintype.card N : ℝ) ^ 2 := by
  classical
  have h := covarianceMarginal_trace e ho (1 : Matrix I I ℂ)
  rw [hermitian_basis_identity_marginal e hexp, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one, Matrix.trace_one] at h
  have hh := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero] at hh
  rw [pow_two]
  exact hh.symm

/-- Both reference covariances use the same strictly positive spectral floor. -/
theorem stateProbe_references [DecidableEq I]
    {Q A : Type*} [Fintype Q] [Fintype A] (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (M K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hsq : ∀ x a, K x a * K x a = M x a)
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (ho : ∀ i j, (e i * e j).trace = if i = j then 1 else 0)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    {ρ : Matrix N N ℂ} (hρ : ρ.PosDef) (ht : ρ.trace.re = 1)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ lam : ℝ, 0 < lam ∧
      let P₀ : Matrix I I ℂ := (s ^ 2 * lam ^ 2) • 1
      let T₀ : Matrix I I ℂ := lam ^ 2 • 1
      (P₀, T₀) ∈ (listCovariances e ρ (blockCovarianceDefect e p M) s).prod
        (testCovariances (stateProbe e ρ)) ∧ P₀.PosDef ∧ T₀.PosDef := by
  classical
  obtain ⟨lam, hl, hfloor, hn⟩ := exists_state_floor hρ ht
  refine ⟨lam, hl, reference_covariances e ρ _ _ hs hl ?_ ?_
    (stateProbe_identity_cap e he hexp hl hfloor)⟩
  · rw [hermitian_basis_identity_marginal e hexp]
    have hc : (s ^ 2 * lam ^ 2) * (Fintype.card N : ℝ) ≤ lam := by
      have hsn : s ^ 2 ≤ 1 := by nlinarith
      calc
        _ = s ^ 2 * lam * ((Fintype.card N : ℝ) * lam) := by ring
        _ ≤ 1 * lam * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_right hsn hl.le) hn (by positivity) (by positivity)
        _ = _ := by ring
    have hh := Matrix.PosSemidef.one (n := N) (R := ℂ)
    have hdiff := hh.smul (a := lam - (s ^ 2 * lam ^ 2) * (Fintype.card N : ℝ))
      (sub_nonneg.mpr hc)
    have ht' := hfloor.add hdiff
    convert ht' using 1
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  · have hreal : (1 : Matrix I I ℂ) ∈ realCovariance I :=
      ⟨Matrix.PosSemidef.one, fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩
    have hcol (i : I) : covarianceColumn e (1 : Matrix I I ℂ) i = e i := by
      simp [covarianceColumn, rotateList, CFC.sqrt_one, Matrix.one_apply]
    have hbound : blockCovarianceDefect e p M 1 ≤ (Fintype.card I : ℝ) := by
      rw [blockCovarianceDefect_columns e he p M hreal]
      simp only [hcol]
      calc
        _ ≤ ∑ i, hsSquare (e i) := sum_le_sum fun i _ => blockDefect_le_mass p hp M K hK hsq _
        _ = _ := by simp only [hsSquare, (he _).eq, ho, ite_true, Complex.one_re, sum_const,
          card_univ, nsmul_eq_mul, mul_one]
    rw [hermitian_basis_card e ho hexp] at hbound
    refine (mul_le_mul_of_nonneg_left hbound (sq_nonneg lam)).trans ?_
    rw [← mul_pow, mul_comm lam]
    have hnn : 0 ≤ (Fintype.card N : ℝ) * lam := by positivity
    nlinarith


/-- On the faithful support the homogeneous test has exactly the same
content as the coefficient bound; no division by a zero state weight remains. -/
theorem probe_bound_of_stateProbe {J : Type*} [Fintype J]
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    {ρ : Matrix N N ℂ} (hρ : ρ.PosDef)
    (W : J → Matrix N N ℂ) {c : ℝ}
    (h : ∀ z, stateProbe e ρ z (listGram e W) ≤ c) : ListProbeBound ρ W c := by
  intro v w
  by_cases hv : v = 0
  · simp [hv, realForm]
  by_cases hw : w = 0
  · simp [hw, realForm]
  have pos (u : N → ℂ) (hu : u ≠ 0) : 0 < realForm ρ u u :=
    (Complex.pos_iff.mp (hρ.dotProduct_mulVec_pos hu)).1
  have hh := h (v,w)
  rw [stateProbe_apply, listGram_probe e he hexp] at hh
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos (pos v hv) (pos w hw))).mp hh

end Papers.LowTotalDegree.RevisedTensor
