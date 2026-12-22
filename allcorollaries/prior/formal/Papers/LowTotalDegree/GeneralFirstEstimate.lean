module

public import Papers.LowTotalDegree.TailContractions
public import Papers.LowTotalDegree.StrategyMatrix
public import Papers.LowTotalDegree.Spectral
import Mathlib.Tactic

/-! Normalized tracial-tail reduction for the general-state first estimate. -/

@[expose] public section

namespace Papers.LowTotalDegree.GeneralFirstEstimate

open Matrix Finset FirstEstimateTail
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-- The common change-of-basis operation, also allowing a rectangular isometry. -/
def compress {n m : Type*} [Fintype n] (V : Matrix n m ℂ) (A : Matrix n n ℂ) :
    Matrix m m ℂ := Vᴴ * A * V

lemma compress_mul {n m : Type*} [Fintype n] [Fintype m] {V : Matrix n m ℂ}
    [DecidableEq n] (hV : V * Vᴴ = 1) (A B : Matrix n n ℂ) :
    compress V (A * B) = compress V A * compress V B := by
  simp only [compress, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hV, Matrix.one_mul]

lemma compress_trace {n m : Type*} [Fintype n] [Fintype m] {V : Matrix n m ℂ}
    [DecidableEq n] (hV : V * Vᴴ = 1) (A : Matrix n n ℂ) :
    (compress V A).trace = A.trace := by
  rw [compress, Matrix.mul_assoc, trace_mul_comm Vᴴ, Matrix.mul_assoc, hV, Matrix.mul_one]

lemma compress_isPOVM {n m G : Type*} [Fintype n] [Fintype G] [DecidableEq n] [DecidableEq m]
    {V : Matrix n m ℂ} (hV : Vᴴ * V = 1) {A : G → Matrix n n ℂ}
    (hA : Comparison.IsPOVM A) : Comparison.IsPOVM (fun g => compress V (A g)) := by
  refine ⟨fun g => (hA.1 g).conjTranspose_mul_mul_same V, ?_⟩
  simp only [compress, ← Matrix.sum_mul, ← Matrix.mul_sum, hA.2, Matrix.mul_one, hV]

/-- Enlarge a POVM by a single default effect on the complement of an isometry. -/
def extend {n m L : Type*} [Fintype m] [DecidableEq n] [DecidableEq L]
    (V : Matrix n m ℂ) (F : L → Matrix m m ℂ) (l₀ : L) (l : L) : Matrix n n ℂ :=
  V * F l * Vᴴ + if l = l₀ then 1 - V * Vᴴ else 0

lemma extend_isPOVM {n m L : Type*} [Fintype n] [Fintype m] [Fintype L]
    [DecidableEq n] [DecidableEq m] [DecidableEq L] {V : Matrix n m ℂ} (hV : Vᴴ * V = 1)
    {F : L → Matrix m m ℂ} (hF : Comparison.IsPOVM F) (l₀ : L) :
    Comparison.IsPOVM (extend V F l₀) := by
  constructor
  · intro a
    unfold extend
    refine ((hF.1 a).mul_mul_conjTranspose_same V).add ?_
    split_ifs
    · exact (Round.isProj_of_isometry hV).one_sub.posSemidef
    · exact PosSemidef.zero
  · simp only [extend, Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, hF.2,
      Matrix.mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    abel

/-- The coordinate inclusion of a tail of rank j+1. -/
def tailIso {D : ℕ} (j : Fin D) : Matrix (Fin D) (Fin ((j : ℕ) + 1)) ℂ :=
  StrategyMatrix.basisEmbed (Fin.castLE (Nat.succ_le_of_lt j.isLt))

lemma tailIso_isometry {D : ℕ} (j : Fin D) : (tailIso j)ᴴ * tailIso j = 1 :=
  StrategyMatrix.basisEmbed_isometry (fun _ _ h => Fin.ext (congrArg (fun a : Fin D => (a : ℕ)) h))

lemma tailIso_projection {D : ℕ} (j : Fin D) : tailIso j * (tailIso j)ᴴ = tailProjection j := by
  ext k l
  simp only [tailIso, StrategyMatrix.basisEmbed, Matrix.mul_apply, Matrix.of_apply,
    conjTranspose_apply, tailProjection]
  by_cases hk : (k : ℕ) ≤ j
  · let a : Fin ((j : ℕ) + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    rw [Finset.sum_eq_single a]
    · have ha : Fin.castLE (Nat.succ_le_of_lt j.isLt) a = k := Fin.ext rfl
      rw [ha, ite_eq_left rfl, one_mul, diagonal_apply]
      by_cases h : k = l
      · subst l; simp [hk]
      · simp [h, Ne.symm h]
    · intro b _ hb
      have hneq : k ≠ Fin.castLE (Nat.succ_le_of_lt j.isLt) b := fun he =>
        hb (Fin.ext (congrArg Fin.val he).symm)
      simp [hneq]
    · simp
  · rw [diagonal_apply]
    simp only [ite_eq_right hk, ite_self]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : k ≠ Fin.castLE (Nat.succ_le_of_lt j.isLt) a := by
      intro h
      apply hk
      have ha := congrArg Fin.val h
      change (k : ℕ) = a at ha
      omega
    simp [hne]

lemma compress_group {n m T L A : Type*} [Fintype n] [Fintype L] [DecidableEq A]
    (V : Matrix n m ℂ) (ev : T → L → A) (F : L → Matrix n n ℂ) (i : T) (a : A) :
    compress V (Merge.group ev F i a) = Merge.group ev (fun l => compress V (F l)) i a := by
  simp only [compress, Merge.group, Matrix.mul_sum, Matrix.sum_mul]

lemma dsq_compress {n m A : Type*} [Fintype n] [Fintype m] [Fintype A] [DecidableEq m]
    {V : Matrix n m ℂ} (hV : Vᴴ * V = 1) (B C : A → Matrix n n ℂ) :
    Comparison.dsq (V * Vᴴ) B C =
      Comparison.dsq (1 : Matrix m m ℂ)
        (fun a => compress V (B a)) (fun a => compress V (C a)) := by
  have h0 : (V * Vᴴ * (V * Vᴴ)).trace = (1 : Matrix m m ℂ).trace := by
    rw [Matrix.mul_assoc V Vᴴ, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul,
      trace_mul_comm V, hV]
  have h1 (a : A) :
      (B a * (V * Vᴴ) * C a * (V * Vᴴ)).trace =
        (compress V (B a) * compress V (C a)).trace := by
    simp only [compress, Matrix.mul_assoc]
    rw [trace_mul_comm Vᴴ]
    simp only [Matrix.mul_assoc]
  simp only [Comparison.dsq, Matrix.mul_one, h0, h1]

lemma compress_extend {n m L : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [DecidableEq L] {V : Matrix n m ℂ} (hV : Vᴴ * V = 1) (F : L → Matrix m m ℂ)
    (l₀ l : L) : compress V (extend V F l₀ l) = F l := by
  simp only [compress, extend, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  split_ifs
  · simp [Matrix.sub_mul, Matrix.mul_assoc, hV]
  · simp

lemma tailWordLoss_extend {D : ℕ} {I A L : Type*} [Fintype I] [Fintype A] [Fintype L]
    [DecidableEq A] [DecidableEq L] (j : Fin D) (q : I → ℝ) (B : I → A → Matrix (Fin D) (Fin D) ℂ)
    (ev : I → L → A) (F : L → Matrix (Fin ((j : ℕ) + 1)) (Fin ((j : ℕ) + 1)) ℂ) (l₀ : L) :
    tailWordLoss q B ev j (extend (tailIso j) F l₀) =
      Merge.eV q (fun i a => compress (tailIso j) (B i a)) ev 1 F / ((j : ℕ) + 1 : ℝ) := by
  unfold tailWordLoss Merge.eV
  apply congrArg (fun z : ℝ => z / ((j : ℕ) + 1 : ℝ))
  refine sum_congr rfl fun i _ => ?_
  rw [← tailIso_projection j, dsq_compress (tailIso_isometry j)]
  simp only [compress_group, compress_extend (tailIso_isometry j)]

/-- Diagonalize a positive coefficient in an orthonormal basis ordered by decreasing eigenvalue. -/
theorem exists_orderedSchmidt {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (hX1 : (X * X).trace.re = 1) :
    ∃ (U : Matrix n (Fin (Fintype.card n)) ℂ) (lam : ℕ → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Antitone lam ∧ lam (Fintype.card n) = 0 ∧
      (∑ k : Fin (Fintype.card n), lam k = 1) ∧ compress U X = spectralState lam := by
  let D := Fintype.card n
  let e : Fin D ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let H := hX.isHermitian
  let U : Matrix n n ℂ := H.eigenvectorUnitary
  let W : Matrix n (Fin D) ℂ := U.submatrix id e
  let lam (k : ℕ) : ℝ := if hk : k < D then (H.eigenvalues₀ ⟨k, hk⟩)^2 else 0
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
  have hUt : U * Uᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have hW : Wᴴ * W = 1 := by
    rw [show Wᴴ = Uᴴ.submatrix e (Equiv.refl n) by simp [W]]
    change Uᴴ.submatrix e (Equiv.refl n) * U.submatrix (Equiv.refl n) e = _
    rw [submatrix_mul_equiv, hU, submatrix_one_equiv]
  have hWt : W * Wᴴ = 1 := by
    rw [show Wᴴ = Uᴴ.submatrix e (Equiv.refl n) by simp [W]]
    change U.submatrix (Equiv.refl n) e * Uᴴ.submatrix e (Equiv.refl n) = _
    rw [submatrix_mul_equiv, hUt, submatrix_one_equiv]
  have hnn (k : Fin D) : 0 ≤ H.eigenvalues₀ k := by
    simpa [Matrix.IsHermitian.eigenvalues, e] using hX.eigenvalues_nonneg (e k)
  have hanti : Antitone lam := by
    intro a b hab
    by_cases hb : b < D
    · have ha := lt_of_le_of_lt hab hb
      simp only [lam, dite_eq_left ha, dite_eq_left hb]
      exact pow_le_pow_left₀ (hnn _) (H.eigenvalues₀_antitone hab) _
    · rw [show lam b = 0 by simp [lam, hb]]
      unfold lam
      split_ifs <;> positivity
  have hD : lam D = 0 := by simp [lam]
  have hdiag : compress W X = spectralState lam := by
    have hx : X = U * diagonal (fun k => (H.eigenvalues k : ℂ)) * Uᴴ := by
      have he := H.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at he
      exact he
    have hDX : Uᴴ * X * U = diagonal (fun k => (H.eigenvalues k : ℂ)) := by
      conv_lhs => rw [hx]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, Matrix.mul_one]
    unfold compress
    rw [show Wᴴ = Uᴴ.submatrix e (Equiv.refl n) by simp [W]]
    change Uᴴ.submatrix e (Equiv.refl n) * X.submatrix (Equiv.refl n) (Equiv.refl n) *
      U.submatrix (Equiv.refl n) e = _
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hDX, submatrix_diagonal_equiv]
    unfold spectralState
    congr 1
    funext k
    have hk : (k : ℕ) < D := k.isLt
    simp [Matrix.IsHermitian.eigenvalues, e, lam, hk, Real.sqrt_sq (hnn k)]
  refine ⟨W, lam, hW, hWt, hanti, hD, ?_, hdiag⟩
  rw [← spectralState_sq_trace hanti hD, ← hdiag, ← compress_mul hWt, compress_trace hWt, hX1]


section SignOptimization

variable {D : ℕ} {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

lemma contract_compress {n m : Type*} [Fintype n] [DecidableEq n] [DecidableEq m]
    {V : Matrix n m ℂ} (hV : Vᴴ * V = 1) {B : Matrix n n ℂ}
    (hB₁ : (1 - B).PosSemidef) (hB₂ : (1 + B).PosSemidef) :
    (1 - compress V B).PosSemidef ∧ (1 + compress V B).PosSemidef := by
  exact ⟨by simpa only [compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV] using
    hB₁.conjTranspose_mul_mul_same V,
    by simpa only [compress, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV] using
    hB₂.conjTranspose_mul_mul_same V⟩

lemma involution_bounds {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ}
    (hH : H.IsHermitian) (hH2 : H * H = 1) :
    (1 - H).PosSemidef ∧ (1 + H).PosSemidef := by
  have h₁ := posSemidef_self_mul_conjTranspose (1 - H)
  have h₂ := posSemidef_self_mul_conjTranspose (1 + H)
  have h₁' : (1 / 2 : ℂ) • ((1 - H) * (1 - H)ᴴ) = 1 - H := by
    simp only [conjTranspose_sub, hH.eq, conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hH2, smul_sub]
    module
  have h₂' : (1 / 2 : ℂ) • ((1 + H) * (1 + H)ᴴ) = 1 + H := by
    simp only [conjTranspose_add, hH.eq, conjTranspose_one, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hH2, smul_add]
    module
  have hp : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  exact ⟨h₁' ▸ h₁.smul hp, h₂' ▸ h₂.smul hp⟩

lemma tracial_signLoss_nonneg {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {C H : Matrix m m ℂ} (hC₁ : (1 - C).PosSemidef) (hC₂ : (1 + C).PosSemidef)
    (hH₁ : (1 - H).PosSemidef) (hH₂ : (1 + H).PosSemidef) :
    0 ≤ (1 - (C * H).trace.re / Fintype.card m) / 2 := by
  have h₁ := Comparison.re_trace_mul_nonneg hC₁ hH₂
  have h₂ := Comparison.re_trace_mul_nonneg hC₂ hH₁
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_one, trace_sub, trace_add, Complex.sub_re, Complex.add_re, trace_one,
    Complex.natCast_re] at h₁ h₂
  have hd : 0 < (Fintype.card m : ℝ) := by exact_mod_cast Fintype.card_pos
  exact div_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))) (by norm_num)

/-- Correlation on the normalized tail can be written using genuine compressed matrices. -/
lemma trace_tail_compress (j : Fin D) (A B : Matrix (Fin D) (Fin D) ℂ) :
    (A * tailProjection j * B * tailProjection j).trace =
      (compress (tailIso j) A * compress (tailIso j) B).trace := by
  rw [← tailIso_projection j]
  simp only [compress, Matrix.mul_assoc]
  rw [trace_mul_comm (tailIso j)ᴴ]
  simp only [Matrix.mul_assoc]

/-- The optimized Bob sign depends only on the key in the tracial experiment, not on the
whole Alice query. The resulting normalized loss is nonnegative and can only decrease. -/
theorem exists_tail_signs (j : Fin D) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (key : I → K)
    (A : I → Matrix (Fin D) (Fin D) ℂ) (B : K → Matrix (Fin D) (Fin D) ℂ)
    (hA₁ : ∀ i, (1 - A i).PosSemidef) (hA₂ : ∀ i, (1 + A i).PosSemidef)
    (hB₁ : ∀ i, (1 - B i).PosSemidef) (hB₂ : ∀ i, (1 + B i).PosSemidef) :
    ∃ (H : K → Matrix (Fin ((j : ℕ) + 1)) (Fin ((j : ℕ) + 1)) ℂ) (e : ℝ),
      (∀ k, (H k).IsHermitian ∧ H k * H k = 1) ∧
      e = (∑ i, w i * (1 - (compress (tailIso j) (A i) * H (key i)).trace.re /
        ((j : ℕ) + 1 : ℝ)) / 2) ∧
      0 ≤ e ∧ e ≤ ∑ i, w i * compressedSignLoss j (A i) (B (key i)) := by
  let A' := fun i => compress (tailIso j) (A i)
  let B' := fun k => compress (tailIso j) (B k)
  have hAC (i : I) := contract_compress (tailIso_isometry j) (hA₁ i) (hA₂ i)
  have hBC (k : K) := contract_compress (tailIso_isometry j) (hB₁ k) (hB₂ k)
  have hAH (i : I) : (A' i).IsHermitian := by
    have hp := (hAC i).1.isHermitian
    simp only [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one] at hp
    exact (sub_right_inj.mp hp)
  obtain ⟨H, hH, hc⟩ := exists_conditional_trace_maximizing_sign w key A' hAH B'
    (fun k => (hBC k).1) (fun k => (hBC k).2)
  let e := ∑ i, w i * (1 - (A' i * H (key i)).trace.re / ((j : ℕ) + 1 : ℝ)) / 2
  have hsum : ∑ i, w i * (A' i * B' (key i)).trace.re ≤
      ∑ i, w i * (A' i * H (key i)).trace.re := by
    have hs (M : K → Matrix (Fin ((j : ℕ) + 1)) (Fin ((j : ℕ) + 1)) ℂ) :
        ∑ k, ∑ i ∈ univ.filter (fun i => key i = k), w i * (A' i * M k).trace.re =
          ∑ i, w i * (A' i * M (key i)).trace.re := by
      rw [← sum_fiberwise univ key (fun i => w i * (A' i * M (key i)).trace.re)]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]
    rw [← hs B', ← hs H]
    exact sum_le_sum fun k _ => hc k
  refine ⟨H, e, hH, rfl, ?_, ?_⟩
  · unfold e
    apply sum_nonneg
    intro i _
    rw [mul_div_assoc]
    apply mul_nonneg (hw i)
    have hh := involution_bounds (hH (key i)).1 (hH (key i)).2
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      tracial_signLoss_nonneg (hAC i).1 (hAC i).2 hh.1 hh.2
  · simp only [e, compressedSignLoss, trace_tail_compress, mul_sub, mul_one,
      ← sum_div, sum_sub_distrib, ← mul_div_assoc]
    gcongr

end SignOptimization


lemma herm_of_bounds {n : Type*} [DecidableEq n] {A : Matrix n n ℂ}
    (h : (1 - A).PosSemidef) : A.IsHermitian := by
  have he := h.isHermitian.eq
  rwa [conjTranspose_sub, conjTranspose_one, sub_right_inj] at he

lemma square_contract_of_bounds {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA₁ : (1 - A).PosSemidef) (hA₂ : (1 + A).PosSemidef) : (1 - A * A).PosSemidef := by
  let h := herm_of_bounds hA₁
  have hlo (k : n) : -1 ≤ Joint.Spec.ev h k := by
    apply Joint.Spec.ev_ge h (c := -1) ?_ k
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
      sub_neg_eq_add, add_comm] using hA₂
  have hhi (k : n) : Joint.Spec.ev h k ≤ 1 :=
    Joint.Spec.ev_le h (by simpa only [Complex.ofReal_one, one_smul] using hA₁) k
  have hp := Joint.Spec.fc_psd h (g := fun x => 1 - x * x) (fun k => by
    nlinarith [mul_nonneg (by linarith [hlo k] : 0 ≤ 1 + Joint.Spec.ev h k)
      (by linarith [hhi k] : 0 ≤ 1 - Joint.Spec.ev h k)])
  rwa [Joint.Spec.fc_sub, Joint.Spec.fc_one, ← Joint.Spec.fc_mul,
    Joint.Spec.fc_id'] at hp

/-- Reduction from a spectral state to the available normalized tracial word estimates.
The sign weights and word weights may use different, explicitly specified query spaces. -/
theorem spectral_first_estimate {D : ℕ} {Q I K A L : Type*} [Fintype Q] [Fintype I] [Fintype K]
    [Fintype A] [Fintype L] [DecidableEq K] [DecidableEq A] [DecidableEq L]
    {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0) (hnorm : ∑ k : Fin D, lam k = 1)
    (q : Q → ℝ) (M : Q → A → Matrix (Fin D) (Fin D) ℂ) (ev : Q → L → A) (l₀ : L)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (key : I → K)
    (A₀ : I → Matrix (Fin D) (Fin D) ℂ) (B₀ : K → Matrix (Fin D) (Fin D) ℂ)
    (hA₁ : ∀ i, (1 - A₀ i).PosSemidef) (hA₂ : ∀ i, (1 + A₀ i).PosSemidef)
    (hB₁ : ∀ k, (1 - B₀ k).PosSemidef) (hB₂ : ∀ k, (1 + B₀ k).PosSemidef)
    {δ R : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδeq : ∑ i, w i * signLoss (spectralState lam) (A₀ i) (B₀ (key i)) = δ / 2)
    (htracial : ∀ (j : Fin D)
      (H : K → Matrix (Fin ((j : ℕ) + 1)) (Fin ((j : ℕ) + 1)) ℂ) (e : ℝ),
      (∀ k, (H k).IsHermitian ∧ H k * H k = 1) →
      e = (∑ i, w i * (1 - (compress (tailIso j) (A₀ i) * H (key i)).trace.re /
        ((j : ℕ) + 1 : ℝ)) / 2) → 0 ≤ e →
      ∃ F : L → Matrix (Fin ((j : ℕ) + 1)) (Fin ((j : ℕ) + 1)) ℂ, Comparison.IsPOVM F ∧
        Merge.eV q (fun i a => compress (tailIso j) (M i a)) ev 1 F / ((j : ℕ) + 1 : ℝ) ≤
          2 ^ 26 * (1 + R) * e ^ (1 / 8 : ℝ)) :
    ∃ G : L → Matrix (Fin D) (Fin D) ℂ, Comparison.IsPOVM G ∧
      Merge.eV q M ev (spectralState lam) G ≤ 2 ^ 27 * (1 + R) * δ ^ (1 / 16 : ℝ) := by
  choose H e hH heq he hecmp using
    fun j => exists_tail_signs j w hw key A₀ B₀ hA₁ hA₂ hB₁ hB₂
  choose F hF hFerr using fun j => htracial j (H j) (e j) (hH j) (heq j) (he j)
  have hmean := mean_tailSignLoss_le_contr hanti hD hnorm w hw hw1 A₀ (B₀ ∘ key)
    (fun i => herm_of_bounds (hA₁ i)) (fun i => herm_of_bounds (hB₁ (key i)))
    (fun i => square_contract_of_bounds (hA₁ i) (hA₂ i))
    (fun i => square_contract_of_bounds (hB₁ (key i)) (hB₂ (key i))) hδeq e hecmp
  refine first_estimate_of_tail_word_bounds hanti hD hnorm q M ev
    (fun j => extend (tailIso j) (F j) l₀) (fun j => extend_isPOVM (tailIso_isometry j) (hF j) l₀)
    l₀ hR hδ hδ1 e he hmean (fun j => ?_)
  rw [tailWordLoss_extend]
  exact hFerr j

lemma signLoss_compress {n : Type*} [Fintype n] [DecidableEq n] {D : ℕ}
    {U : Matrix n (Fin D) ℂ} (hUt : U * Uᴴ = 1) (X A B : Matrix n n ℂ) :
    signLoss (compress U X) (compress U A) (compress U B) =
      (1 - (A * X * B * X).trace.re) / 2 := by
  unfold signLoss
  rw [← compress_mul hUt, ← compress_mul hUt, ← compress_mul hUt, compress_trace hUt]

lemma eV_compress {n m Q A L : Type*} [Fintype n] [Fintype m] [Fintype Q] [Fintype A]
    [Fintype L] [DecidableEq n] [DecidableEq m] [DecidableEq A]
    {U : Matrix n m ℂ} (hUt : U * Uᴴ = 1) (q : Q → ℝ) (M : Q → A → Matrix n n ℂ)
    (ev : Q → L → A) (X : Matrix n n ℂ) (F : L → Matrix n n ℂ) :
    Merge.eV q (fun i a => compress U (M i a)) ev (compress U X) (fun l => compress U (F l)) =
      Merge.eV q M ev X F := by
  unfold Merge.eV
  refine sum_congr rfl fun i _ => ?_
  congr 1
  simp only [Comparison.dsq, ← compress_group, ← compress_mul hUt, compress_trace hUt]


lemma compress_comp {n m k : Type*} [Fintype n] [Fintype m] (U : Matrix n m ℂ)
    (V : Matrix m k ℂ) (A : Matrix n n ℂ) :
    compress V (compress U A) = compress (U * V) A := by
  simp only [compress, conjTranspose_mul, Matrix.mul_assoc]

/-- First estimate on a positive coefficient matrix. The tracial predictor hypothesis is
needed only on isometric compressions of the original query POVMs and signs. -/
theorem matrix_first_estimate {n Q I K A L : Type*} [Fintype n] [DecidableEq n]
    [Fintype Q] [Fintype I] [Fintype K] [Fintype A] [Fintype L]
    [DecidableEq K] [DecidableEq A] [DecidableEq L]
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (hX1 : (X * X).trace.re = 1)
    (q : Q → ℝ) (M : Q → A → Matrix n n ℂ) (ev : Q → L → A) (l₀ : L)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (key : I → K)
    (A₀ : I → Matrix n n ℂ) (B₀ : K → Matrix n n ℂ)
    (hA₁ : ∀ i, (1 - A₀ i).PosSemidef) (hA₂ : ∀ i, (1 + A₀ i).PosSemidef)
    (hB₁ : ∀ k, (1 - B₀ k).PosSemidef) (hB₂ : ∀ k, (1 + B₀ k).PosSemidef)
    {δ R : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδeq : ∑ i, w i * (1 - (A₀ i * X * B₀ (key i) * X).trace.re) / 2 = δ / 2)
    (htracial : ∀ (d : ℕ) (V : Matrix n (Fin (d + 1)) ℂ), Vᴴ * V = 1 →
      ∀ (H : K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (e : ℝ),
        (∀ k, (H k).IsHermitian ∧ H k * H k = 1) →
        e = (∑ i, w i * (1 - (compress V (A₀ i) * H (key i)).trace.re / (d + 1 : ℝ)) / 2) →
        0 ≤ e →
        ∃ F : L → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ, Comparison.IsPOVM F ∧
          Merge.eV q (fun i a => compress V (M i a)) ev 1 F / (d + 1 : ℝ) ≤
            2 ^ 26 * (1 + R) * e ^ (1 / 8 : ℝ)) :
    ∃ G : L → Matrix n n ℂ, Comparison.IsPOVM G ∧
      Merge.eV q M ev X G ≤ 2 ^ 27 * (1 + R) * δ ^ (1 / 16 : ℝ) := by
  obtain ⟨U, lam, hU, hUt, hanti, hD, hn, hXs⟩ := exists_orderedSchmidt hX hX1
  let M' := fun i a => compress U (M i a)
  let A' := fun i => compress U (A₀ i)
  let B' := fun k => compress U (B₀ k)
  have hδ' : ∑ i, w i * signLoss (spectralState lam) (A' i) (B' (key i)) = δ / 2 := by
    rw [← hXs]
    simp only [A', B', signLoss_compress hUt, ← mul_div_assoc, hδeq]
  have hAC (i : I) := contract_compress hU (hA₁ i) (hA₂ i)
  have hBC (k : K) := contract_compress hU (hB₁ k) (hB₂ k)
  obtain ⟨F, hF, hFerr⟩ := spectral_first_estimate hanti hD hn q M' ev l₀
    w hw hw1 key A' B' (fun i => (hAC i).1) (fun i => (hAC i).2)
    (fun k => (hBC k).1) (fun k => (hBC k).2) hR hδ hδ1 hδ' (fun j H e hH heq he => by
      have hv : (U * tailIso j)ᴴ * (U * tailIso j) = 1 := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul,
          tailIso_isometry]
      have ht := htracial j (U * tailIso j) hv H e hH
        (by simpa only [A', compress_comp] using heq) he
      simpa only [M', compress_comp] using ht)
  let G := extend U F l₀
  refine ⟨G, extend_isPOVM hU hF l₀, ?_⟩
  rw [← eV_compress hUt, hXs]
  simpa only [G, M', compress_extend hU] using hFerr

end Papers.LowTotalDegree.GeneralFirstEstimate
