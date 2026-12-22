module
public import Papers.LowTotalDegree.BCSHalting.CenterPolarFixed
public import Papers.LowTotalDegree.BCSHalting.WeightedExpansionMasks
import Mathlib.Tactic

/-! On expanding chosen blocks of small relative boundary, bounded
center vectors that asymptotically commute with the polar action
are asymptotically scalar in the actual normalized corner metric. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterPolarErgodic
open Filter Matrix Finset CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized
open CenterBlockVariance CenterPolarFixed CornerLocalConjugation CornerWordTransport
open WeightedCutBoundary WeightedCutIteration WeightedCutGlobal WeightedExpansionMasks
open WeightedAlmostErgodic WeightedCoareaEnergy HeldRestrictedKernel
open scoped BigOperators Topology Matrix.Norms.Frobenius

variable {ι S : Type} [Fintype S] [Nonempty S]
variable {l : Filter ι}

theorem polar_fixed_asymptotic_scalar
    (J : ι → Type) (n : ι → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    (A : ∀ i, Atoms (J i) (n i))
    (U : ∀ i, S → unitary (Matrix (n i) (n i) ℂ))
    (B : ∀ i, Finset (J i)) (f : ∀ i, J i → ℝ)
    (V : ∀ i, S → CornerUnitary (cutProj (A i) (cutBits (B i))))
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
  have hsum (i : ι) (u : S) :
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

end Papers.LowTotalDegree.BCSHalting.CenterPolarErgodic
