import Papers.LowTotalDegree.BCSHalting.TracialPolarErgodic

set_option autoImplicit false

/-! Growing-generator form of the checked CenterPolarErgodic and
TracialPolarErgodic arguments. The distinguished walk is the same actual
weighted walk. Its roots may vary with the coefficient spaces. -/
namespace HaltingLCS.ActualSelectedBlock

open Papers.LowTotalDegree.BCSHalting
open Filter Matrix Finset TracialMatrixQuotient TracialActionGeometry TracialCoordinateTrace
open TracialQuotientAction TracialPolarErgodic
open CornerBasisTransfer CornerCoordinateMatrix CornerWordTransport
open CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized CenterBlockVariance
open HeldRestrictedKernel WeightedCutBoundary WeightedCutIteration
open WeightedCutGlobal WeightedAlmostErgodic WeightedCoareaEnergy WeightedExpansionMasks
open CenterPolarFixed CornerLocalConjugation
open scoped BigOperators Topology Matrix.Norms.Frobenius

noncomputable section

variable {ι : Type} {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
variable {l : Filter ι}

theorem variable_polar_fixed_asymptotic_scalar
    (J : ι → Type) (n : ι → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    (A : ∀ i, Atoms (J i) (n i))
    (U : ∀ i, S i → unitary (Matrix (n i) (n i) ℂ))
    (B : ∀ i, Finset (J i)) (f : ∀ i, J i → ℝ)
    (V : ∀ i, S i → CornerUnitary (cutProj (A i) (cutBits (B i))))
    (hB : ∀ i, 0 < (cutProj (A i) (cutBits (B i))).trace.re)
    (hf : ∀ i t, |f i t| ≤ 1) (hs : ∀ i t, t ∉ B i → f i t = 0)
    {c : ℝ} (hc : 0 < c)
    (hex : ∀ᶠ i in l, Expands (μ (A i)) (fun T => boundary (w (A i) (U i)) (cutBits T)) c (B i))
    (hExit : Tendsto (fun i => boundary (w (A i) (U i)) (cutBits (B i)) /
      cutMass (μ (A i)) (cutBits (B i))) l (𝓝 0))
    (p q : ι → ℝ) (hp : Tendsto p l (𝓝 0)) (hq : Tendsto q l (𝓝 0))
    (hpU : ∀ i u, ‖(U i u : Matrix (n i) (n i) ℂ) * cutProj (A i) (cutBits (B i)) -
        (V i u).val‖ / Real.sqrt (cutProj (A i) (cutBits (B i))).trace.re ≤ p i)
    (hqU : ∀ i u, ‖comm (V i u).val (form (A i) (f i))‖ /
        Real.sqrt (cutProj (A i) (cutBits (B i))).trace.re ≤ q i) :
    Tendsto (fun i =>
      ‖form (A i) (f i) -
        (cornerMean (A i) (cutBits (B i)) (f i) : ℂ) • cutProj (A i) (cutBits (B i))‖ ^ 2 /
        (cutProj (A i) (cutBits (B i))).trace.re) l (𝓝 0) := by
  let E (i : ι) := energy (heldWeight (μ (A i)) (w (A i) (U i)) (cutBits (B i))) (f i)
  have hμ (i : ι) (j : J i) : 0 ≤ μ (A i) j :=
    div_nonneg (weight_nonneg (A i) j) (by positivity)
  have hM (i : ι) : 0 < cutMass (μ (A i)) (cutBits (B i)) := by
    rw [cutMass_normalized]; exact div_pos (hB i) (by positivity)
  have hf0 (i : ι) (j : J i) : cutBits (B i) j = false → f i j = 0 := by
    intro h
    apply hs
    simpa only [cutBits, decide_eq_false_iff_not] using h
  have hsum (i : ι) (u : S i) :
      ‖comm (U i u : Matrix (n i) (n i) ℂ) (form (A i) (f i))‖ /
        Real.sqrt (cutProj (A i) (cutBits (B i))).trace.re ≤ q i + 2 * p i := by
    have ht := div_le_div_of_nonneg_right (comm_polar_bound (A i) (cutBits (B i)) (f i)
      (hf i) (hf0 i) (U i u) (V i u))
      (Real.sqrt_nonneg (cutProj (A i) (cutBits (B i))).trace.re)
    rw [add_div, mul_div_assoc] at ht
    exact ht.trans (add_le_add (hqU i u) (mul_le_mul_of_nonneg_left (hpU i u) (by norm_num)))
  have hEbound (i : ι) : E i ≤ (q i + 2 * p i) ^ 2 / 4 :=
    held_energy_of_comm_bound (A i) (cutBits (B i)) (f i) (U i) (hB i)
      (hsum i)
  have hE0 (i : ι) : 0 ≤ E i :=
    energy_nonneg _ _ (heldWeight_nonneg _ _ _ (w_nonneg (A i) (U i)) (hM i))
  have ht : Tendsto (fun i => (q i + 2 * p i) ^ 2 / 4) l (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div] using
      ((hq.add (hp.const_mul 2)).pow 2).div_const 4
  have hE := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hE0 hEbound
  have hroot : Tendsto (fun i => Real.sqrt (2 * E i)) l (𝓝 0) := by
    have h₂ : Tendsto (fun i => 2 * E i) l (𝓝 0) := by
      simpa only [mul_zero] using hE.const_mul 2
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h₂
  have hright := (hroot.add (hExit.const_mul 4)).div_const c
  simp only [mul_zero, add_zero, zero_div] at hright
  have hv : Tendsto (fun i => variance (restrMass (μ (A i)) (cutBits (B i))) (f i)) l (𝓝 0) := by
    apply tendsto_const_nhds.squeeze' hright
    · exact Eventually.of_forall fun i => sum_nonneg fun j _ =>
        mul_nonneg (restrMass_nonneg _ _ (hμ i) (hM i) j) (sq_nonneg _)
    · filter_upwards [hex] with i hExp
      apply (le_div_iff₀ hc).mpr
      rw [mul_comm]
      exact variance_small _ _
        (restrMass_nonneg _ _ (hμ i) (hM i)) (restrMass_sum _ _ (hM i))
        (heldWeight_nonneg _ _ _ (w_nonneg (A i) (U i)) (hM i))
        (heldWeight_symm _ _ _ (w_symm (A i) (U i)))
        (heldWeight_rows _ _ _ (w_rows (A i) (U i))) _ (hf i) hc.le
        (fun s => held_expansion _ _ _ s (hμ i) (w_nonneg (A i) (U i))
          (w_symm (A i) (U i)) (hM i) (expand_masks _ _ _ c hExp))
  apply hv.congr'
  filter_upwards with i
  have hm_eq : restrMass (μ (A i)) (cutBits (B i)) =
      restrMass (weight (A i)) (cutBits (B i)) := by
    funext j
    by_cases hj : cutBits (B i) j = true
    · rw [restrMass, restrMass, ite_eq_left hj, ite_eq_left hj, cutMass_normalized, ← trace_cut, μ]
      field_simp [show (Fintype.card (n i) : ℝ) ≠ 0 by positivity, (hB i).ne']
    · simp [restrMass, hj]
  rw [hm_eq, ← block_variance_eq (A i) (cutBits (B i))]
  have hrest : restrictCoeff (cutBits (B i)) (f i) = f i := by
    funext j
    cases h : cutBits (B i) j <;> simp [restrictCoeff, h, hf0 i j]
  rw [hrest]


variable {J n : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]

theorem variable_fixed_center_scalar (Ω : Ultrafilter ι)
    (A : ∀ i, Atoms (J i) (n i))
    (U : ∀ i, S i → unitary (Matrix (n i) (n i) ℂ))
    (B : ∀ i, Finset (J i)) (f : ∀ i, J i → ℝ)
    (C : ∀ i, CornerCoordinates (cutProj (A i) (cutBits (B i))))
    (V : ∀ i, S i → CornerUnitary (cutProj (A i) (cutBits (B i))))
    (Z : BSeq (fun i => rank (C i)))
    (hZ : ∀ i, Z.val i = coords (C i) (form (A i) (f i)))
    (hB : ∀ i, 0 < (cutProj (A i) (cutBits (B i))).trace.re)
    (hf : ∀ i t, |f i t| ≤ 1) (hs : ∀ i t, t ∉ B i → f i t = 0)
    {c : ℝ} (hc : 0 < c)
    (hex : ∀ᶠ i in (Ω : Filter ι),
      Expands (μ (A i)) (fun T => boundary (w (A i) (U i)) (cutBits T)) c (B i))
    (hExit : Tendsto (fun i => boundary (w (A i) (U i)) (cutBits (B i)) /
      cutMass (μ (A i)) (cutBits (B i))) Ω (𝓝 0))
    (p : ι → ℝ) (hp : Tendsto p Ω (𝓝 0))
    (hpU : ∀ i u, ‖(U i u : Matrix (n i) (n i) ℂ) * cutProj (A i) (cutBits (B i)) -
        (V i u).val‖ / Real.sqrt (cutProj (A i) (cutBits (B i))).trace.re ≤ p i)
    (hfixed : ∀ u : ∀ i, S i,
      inner (embedUnits (fun i => rank (C i)) Ω
        (TracialUnitaryQuotient.q (Ω : Filter ι) (fun i => rank (C i))
          (fun i => cornerUnitary (C i) (V i (u i)))))
        (TracialMatrixQuotient.q (fun i => rank (C i)) Ω Z) =
      TracialMatrixQuotient.q (fun i => rank (C i)) Ω Z) :
    ∃ r : ℝ, ∃ hr : |r| ≤ 1,
      TracialMatrixQuotient.q (fun i => rank (C i)) Ω Z =
      TracialMatrixQuotient.q (fun i => rank (C i)) Ω (scalarSeq _ (fun _ => r) (fun _ => hr)) := by
  let dim (i : ι) := rank (C i)
  let F (i : ι) := form (A i) (f i)
  let Q (i : ι) := cutProj (A i) (cutBits (B i))
  let δ (i : ι) (u : S i) := ‖CornerLocalConjugation.comm (V i u).val (F i)‖ /
    Real.sqrt (Q i).trace.re
  have hf0 (i : ι) (j : J i) : cutBits (B i) j = false → f i j = 0 := by
    intro h
    apply hs
    simpa only [cutBits, decide_eq_false_iff_not] using h
  have hsupp (i : ι) : Q i * F i = F i ∧ F i * Q i = F i :=
    CenterPolarFixed.form_supported (A i) (cutBits (B i)) (f i) (hf0 i)
  have hδ (u : ∀ i, S i) : Tendsto (fun i => δ i (u i)) Ω (𝓝 0) := by
    have ht := (exactAction_mk_fixed dim Ω (fun i => cornerUnitary (C i) (V i (u i))) Z).1 (hfixed u)
    apply ht.congr'
    exact Eventually.of_forall fun i => by
      change norm₂ dim i (_ * Z.val i - Z.val i * _) = δ i (u i)
      rw [hZ i]
      change ‖CornerLocalConjugation.comm (cornerUnitary (C i) (V i (u i))).val
        (coords (C i) (F i))‖ / Real.sqrt (dim i) = δ i (u i)
      exact coords_comm_norm (C i) (F i) (hsupp i).1 (hsupp i).2 (V i (u i))
  classical
  have hMax (i : ι) : ∃ u : S i, ∀ v, δ i v ≤ δ i u := by
    obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ (δ i) Finset.univ_nonempty
    exact ⟨u, fun v => hu v (Finset.mem_univ v)⟩
  choose maxPos htu using hMax
  have ht := hδ maxPos
  have hv := variable_polar_fixed_asymptotic_scalar J n A U B f V hB hf hs hc hex hExit
    p (fun i => δ i (maxPos i)) hp ht hpU htu
  let a (i : ι) := cornerMean (A i) (cutBits (B i)) (f i)
  have ha (i : ι) : |a i| ≤ 1 := by
    have hM : 0 < cutMass (weight (A i)) (cutBits (B i)) := by rw [← trace_cut]; exact hB i
    have hn (j : J i) : 0 ≤ restrMass (weight (A i)) (cutBits (B i)) j :=
      restrMass_nonneg _ _ (weight_nonneg _) hM j
    change |∑ j, restrMass (weight (A i)) (cutBits (B i)) j * f i j| ≤ 1
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul, abs_of_nonneg (hn _)]
    exact (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hf i j) (hn j))).trans_eq
      (by simp only [mul_one, restrMass_sum _ _ hM])
  have he : Tendsto (fun i => norm₂ dim i (Z.val i - (scalarSeq dim a ha).val i)) Ω (𝓝 0) := by
    have hroot := hv.sqrt
    simp only [Real.sqrt_zero] at hroot
    apply hroot.congr'
    exact Eventually.of_forall fun i => by
      have hL : Q i * (F i - (a i : ℂ) • Q i) = F i - (a i : ℂ) • Q i := by
        rw [Matrix.mul_sub, (hsupp i).1, mul_smul_comm]
        change _ - _ • (cutProj (A i) (cutBits (B i)) * cutProj (A i) (cutBits (B i))) = _
        rw [cutProj_sq]
      have hR : (F i - (a i : ℂ) • Q i) * Q i = F i - (a i : ℂ) • Q i := by
        rw [Matrix.sub_mul, (hsupp i).2, smul_mul_assoc]
        change _ - _ • (cutProj (A i) (cutBits (B i)) * cutProj (A i) (cutBits (B i))) = _
        rw [cutProj_sq]
      change Real.sqrt (‖F i - (a i : ℂ) • Q i‖ ^ 2 / (Q i).trace.re) =
        norm₂ dim i (Z.val i - (scalarSeq dim a ha).val i)
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), hZ i]
      change _ = ‖coords (C i) (F i) - (a i : ℂ) • (1 : M dim i)‖ / Real.sqrt (dim i)
      rw [← coords_cut (C i), ← coords_scalar, ← coords_sub, coords_norm (C i) _ hL hR]
  obtain ⟨r, hr, hlim⟩ := scalar_limit dim Ω a ha
  refine ⟨r, hr, (q_eq_iff dim Ω _ _).2 ?_⟩
  have hsum := he.add hlim
  simp only [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun i => norm₂_nonneg _ _ _) (fun i => by
      rw [show Z.val i - (scalarSeq dim (fun _ => r) (fun _ => hr)).val i =
        (Z.val i - (scalarSeq dim a ha).val i) +
          ((scalarSeq dim a ha).val i - (scalarSeq dim (fun _ => r) (fun _ => hr)).val i) by abel]
      exact norm₂_add _ _ _ _)

end
end HaltingLCS.ActualSelectedBlock
