module
public import Papers.LowTotalDegree.BCSHalting.HeldRestrictedKernel
public import Papers.LowTotalDegree.BCSHalting.WeightedMarkovEnergy
import Mathlib.Tactic

/-! Bounded approximate fixed vectors of the actual restricted held
walk converge in the weighted norm to their scalar means. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedApproxFixed
open Filter Finset WeightedAlmostErgodic HeldRestrictedKernel WeightedCoareaEnergy
open WeightedMarkovEnergy
open WeightedCutBoundary
open scoped BigOperators Topology
variable {X : Type} [Fintype X]

def applyWalk (μ : X → ℝ) (w : X → X → ℝ) (f : X → ℝ) (i : X) : ℝ :=
  (∑ j, w i j * f j) / μ i

theorem weight_mul_apply (μ : X → ℝ) (w : X → X → ℝ) (f : X → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hrow : ∀ i, ∑ j, w i j = μ i) (i : X) :
    μ i * applyWalk μ w f i = ∑ j, w i j * f j := by
  unfold applyWalk
  by_cases h : μ i = 0
  · have hz (j : X) : w i j = 0 := by
      apply le_antisymm _ (hw i j)
      calc
        _ ≤ ∑ j, w i j := single_le_sum (fun t _ => hw i t) (mem_univ j)
        _ = 0 := (hrow i).trans h
    simp [h, hz]
  · rw [← mul_div_assoc, mul_div_cancel_left₀ _ h]

theorem energy_le_residual (μ : X → ℝ) (w : X → X → ℝ) (f : X → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) (hw : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i j, w i j = w j i) (hrow : ∀ i, ∑ j, w i j = μ i)
    (hf : ∀ i, |f i| ≤ 1) :
    energy w f ≤ Real.sqrt (∑ i, μ i * (f i - applyWalk μ w f i) ^ 2) := by
  let a (i : X) := Real.sqrt (μ i) * f i
  let b (i : X) := Real.sqrt (μ i) * (f i - applyWalk μ w f i)
  have hv (i : X) : a i * b i = μ i * (f i) ^ 2 - (∑ j, w i j * f i * f j) := by
    have h := weight_mul_apply μ w f hw hrow i
    have he : (∑ j, w i j * f i * f j) = (∑ j, w i j * f j) * f i := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    rw [he, ← h]
    unfold a b
    calc
      _ = (Real.sqrt (μ i) * Real.sqrt (μ i)) * (f i * (f i - applyWalk μ w f i)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hμ i)]; ring
  have he : (∑ i, a i * b i) = energy w f := by
    simp_rw [hv, sum_sub_distrib]
    exact (energy_eq w μ f hs hrow).symm
  have ha : (∑ i, a i ^ 2) ≤ 1 := by
    rw [← h1]
    apply sum_le_sum
    intro i _
    have hf' : f i ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
    rw [show a i ^ 2 = μ i * f i ^ 2 by simp only [a, mul_pow, Real.sq_sqrt (hμ i)]]
    exact (mul_le_mul_of_nonneg_left hf' (hμ i)).trans_eq (mul_one _)
  have hb : (∑ i, b i ^ 2) = ∑ i, μ i * (f i - applyWalk μ w f i) ^ 2 := by
    simp only [b, mul_pow, Real.sq_sqrt (hμ _)]
  rw [← he]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ a b).trans ?_
  rw [hb]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha) (Real.sqrt_nonneg _)).trans_eq
    (by rw [Real.sqrt_one, one_mul])

theorem tendsto_variance_of_held_residual (l : Filter ℕ) (X : ℕ → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (μ : (i : ℕ) → X i → ℝ) (w : (i : ℕ) → X i → X i → ℝ)
    (B : (i : ℕ) → X i → Bool) (f : (i : ℕ) → X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hw : ∀ i x y, 0 ≤ w i x y)
    (hs : ∀ i x y, w i x y = w i y x) (hrow : ∀ i x, ∑ y, w i x y = μ i x)
    (hB : ∀ i, 0 < cutMass (μ i) (B i)) (hf : ∀ i x, |f i x| ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hex : ∀ i t, (∀ x, t x = true → B i x = true) →
      0 < cutMass (μ i) t → cutMass (μ i) t ≤ cutMass (μ i) (B i) / 2 →
      c * cutMass (μ i) t ≤ boundary (w i) t)
    (hExit : Tendsto (fun i => boundary (w i) (B i) / cutMass (μ i) (B i)) l (𝓝 0))
    (hstep : Tendsto (fun i => ∑ x, restrMass (μ i) (B i) x *
      (f i x - applyWalk (restrMass (μ i) (B i)) (heldWeight (μ i) (w i) (B i)) (f i) x) ^ 2)
      l (𝓝 0)) :
    Tendsto (fun i => variance (restrMass (μ i) (B i)) (f i)) l (𝓝 0) := by
  let ν (i : ℕ) := restrMass (μ i) (B i)
  let p (i : ℕ) := heldWeight (μ i) (w i) (B i)
  have hn (i : ℕ) (x : X i) : 0 ≤ ν i x := restrMass_nonneg _ _ (hμ i) (hB i) x
  have hn1 (i : ℕ) : ∑ x, ν i x = 1 := restrMass_sum _ _ (hB i)
  have hp (i : ℕ) (x y : X i) : 0 ≤ p i x y := heldWeight_nonneg _ _ _ (hw i) (hB i) x y
  have hps (i : ℕ) (x y : X i) : p i x y = p i y x := heldWeight_symm _ _ _ (hs i) x y
  have hpr (i : ℕ) (x : X i) : ∑ y, p i x y = ν i x := heldWeight_rows _ _ _ (hrow i) x
  have hsq {g : ℕ → ℝ} (h : Tendsto g l (𝓝 0)) : Tendsto (fun i => Real.sqrt (g i)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h
  have hE := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsq hstep)
    (fun i => energy_nonneg (p i) (f i) (hp i))
    (fun i => energy_le_residual (ν i) (p i) (f i) (hn i) (hn1 i) (hp i) (hps i) (hpr i) (hf i))
  have hE₂ : Tendsto (fun i => 2 * energy (p i) (f i)) l (𝓝 0) := by
    simpa only [mul_zero] using hE.const_mul (2 : ℝ)
  have ht := ((hsq hE₂).add (hExit.const_mul (4 : ℝ))).div_const c
  simp only [mul_zero, add_zero, zero_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => sum_nonneg fun x _ => mul_nonneg (hn i x) (sq_nonneg _))
  intro i
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  exact variance_small (ν i) (p i) (hn i) (hn1 i) (hp i) (hps i) (hpr i)
    (f i) (hf i) hc.le (fun s => held_expansion (μ i) (w i) (B i) s
      (hμ i) (hw i) (hs i) (hB i) (hex i))

end Papers.LowTotalDegree.BCSHalting.WeightedApproxFixed
