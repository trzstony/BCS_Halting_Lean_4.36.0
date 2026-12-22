module
public import Papers.LowTotalDegree.BCSHalting.WeightedCoareaEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Uniform expansion with additive slack forces every bounded
real almost-fixed function to approach its scalar mean. This version
does not need a uniform lower bound on atom masses. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedAlmostErgodic
open MeasureTheory Set Finset WeightedCutBoundary WeightedCoarea WeightedCoareaEnergy
open scoped BigOperators
variable {X : Type} [Fintype X]

def cutMass (μ : X → ℝ) (s : X → Bool) : ℝ :=
  ∑ i, if s i = true then μ i else 0

def productWeights (μ : X → ℝ) (i j : X) : ℝ := μ i * μ j

theorem cutMass_split (μ : X → ℝ) (s : X → Bool) :
    cutMass μ s + cutMass μ (fun i => !s i) = ∑ i, μ i := by
  unfold cutMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases hi : s i <;> simp [hi]

theorem cutMass_nonneg (μ : X → ℝ) (s : X → Bool) (hμ : ∀ i, 0 ≤ μ i) :
    0 ≤ cutMass μ s := by
  apply sum_nonneg
  intro i _
  split
  · exact hμ _
  · rfl

theorem product_boundary (μ : X → ℝ) (s : X → Bool) :
    boundary (productWeights μ) s = cutMass μ s * cutMass μ (fun i => !s i) := by
  unfold boundary cutMass
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  cases s i <;> cases hj : s j <;> simp [hj, productWeights]

theorem product_symmetric_le (μ : X → ℝ) (s : X → Bool)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) :
    symmetricCut (productWeights μ) s ≤
      2 * min (cutMass μ s) (cutMass μ (fun i => !s i)) := by
  rw [symmetricCut_eq (productWeights μ) (fun i j => mul_comm (μ i) (μ j)), product_boundary]
  have h := cutMass_split μ s
  rw [h1] at h
  have ha := cutMass_nonneg μ s hμ
  have hb := cutMass_nonneg μ (fun i => !s i) hμ
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ha1 : cutMass μ s ≤ 1 := by linarith only [h, hb]
  have hb1 : cutMass μ (fun i => !s i) ≤ 1 := by linarith only [h, ha]
  exact le_min
    (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hb1 ha))
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right ha1 hb))

theorem full_integral (f : X → ℝ) (hbox : ∀ i, |f i| ≤ 1) (w : X → X → ℝ) :
    (∫ t in Icc (-1 : ℝ) 1, symmetricCut w (threshold f t)) =
      ∑ i, ∑ j, w i j * |f i - f j| := by
  unfold symmetricCut
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_edge (-1) 1 f i j (w i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => integrable_edge (-1) 1 f i j (w i j)]
  apply sum_congr rfl
  intro j _
  rw [integral_edge]
  have he : edgeSlice (-1) 1 f i j = Ioc (min (f i) (f j)) (max (f i) (f j)) := by
    apply inter_eq_left.mpr
    intro t ht
    have hi := abs_le.mp (hbox i)
    have hj := abs_le.mp (hbox j)
    exact ⟨(le_min hi.1 hj.1).trans ht.1.le, ht.2.trans (max_le hi.2 hj.2)⟩
  rw [he, Real.volume_real_Ioc_of_le (min_le_max), max_sub_min_eq_abs, abs_sub_comm, mul_comm]

theorem integrable_cut (w : X → X → ℝ) (f : X → ℝ) :
    IntegrableOn (fun t => symmetricCut w (threshold f t)) (Icc (-1 : ℝ) 1) := by
  unfold symmetricCut
  exact integrable_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_edge (-1) 1 f i j (w i j))

theorem paired_coarea_bound (μ : X → ℝ) (w : X → X → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) (hs : ∀ i j, w i j = w j i)
    (f : X → ℝ) (hbox : ∀ i, |f i| ≤ 1)
    {c ε : ℝ} (hc : 0 ≤ c)
    (hex : ∀ s, c * min (cutMass μ s) (cutMass μ (fun i => !s i)) ≤ boundary w s + ε) :
    c * (∑ i, ∑ j, productWeights μ i j * |f i - f j|) ≤
      (∑ i, ∑ j, w i j * |f i - f j|) + 4 * ε := by
  have ht (t : ℝ) :
      c * symmetricCut (productWeights μ) (threshold f t) ≤
        symmetricCut w (threshold f t) + 2 * ε := by
    have hp := mul_le_mul_of_nonneg_left (product_symmetric_le μ (threshold f t) hμ h1) hc
    have he := hex (threshold f t)
    rw [symmetricCut_eq w hs]
    linarith only [hp, he]
  have hm := integral_mono ((integrable_cut (productWeights μ) f).const_mul c)
    ((integrable_cut w f).add (integrableOn_const (ne_of_lt measure_Icc_lt_top))) ht
  change (∫ t in Icc (-1 : ℝ) 1, c * symmetricCut (productWeights μ) (threshold f t)) ≤
    (∫ t in Icc (-1 : ℝ) 1, symmetricCut w (threshold f t) + 2 * ε) at hm
  rw [integral_const_mul, integral_add (integrable_cut w f)
    (integrableOn_const (ne_of_lt measure_Icc_lt_top)), full_integral f hbox, full_integral f hbox,
    setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    smul_eq_mul] at hm
  linarith only [hm]

theorem edge_cauchy (μ : X → ℝ) (w : X → X → ℝ) (f : X → ℝ)
    (h1 : ∑ i, μ i = 1) (hw : ∀ i j, 0 ≤ w i j) (hrow : ∀ i, ∑ j, w i j = μ i) :
    (∑ i, ∑ j, w i j * |f i - f j|) ≤ Real.sqrt (2 * energy w f) := by
  let a (p : X × X) := w p.1 p.2
  let b (p : X × X) := w p.1 p.2 * (f p.1 - f p.2) ^ 2
  have ha (p : X × X) : 0 ≤ a p := hw _ _
  have hb (p : X × X) : 0 ≤ b p := mul_nonneg (hw _ _) (sq_nonneg _)
  have hh := Real.sum_sqrt_mul_sqrt_le Finset.univ ha hb
  have he (p : X × X) : Real.sqrt (a p) * Real.sqrt (b p) = w p.1 p.2 * |f p.1 - f p.2| := by
    change Real.sqrt (w p.1 p.2) * Real.sqrt (w p.1 p.2 * (f p.1 - f p.2) ^ 2) = _
    rw [Real.sqrt_mul (hw _ _), ← mul_assoc, Real.mul_self_sqrt (hw _ _), Real.sqrt_sq_eq_abs]
  simp_rw [he, Fintype.sum_prod_type] at hh
  have haSum : (∑ i, ∑ j, a (i, j)) = 1 := by simp only [a, hrow, h1]
  have hbSum : (∑ i, ∑ j, b (i, j)) = 2 * energy w f := by dsimp [b, energy]; ring
  rw [haSum, hbSum, Real.sqrt_one, one_mul] at hh
  exact hh

def variance (μ : X → ℝ) (f : X → ℝ) : ℝ :=
  ∑ i, μ i * (f i - ∑ j, μ j * f j) ^ 2

theorem variance_eq_pair (μ : X → ℝ) (f : X → ℝ) (h1 : ∑ i, μ i = 1) :
    variance μ f = (∑ i, ∑ j, productWeights μ i j * (f i - f j) ^ 2) / 2 := by
  let m := ∑ i, μ i * f i
  have hL : variance μ f = (∑ i, μ i * f i ^ 2) - m ^ 2 := by
    unfold variance
    change (∑ i, μ i * (f i - m) ^ 2) = _
    have he (i : X) : μ i * (f i - m) ^ 2 =
        μ i * f i ^ 2 - (2 * m) * (μ i * f i) + m ^ 2 * μ i := by ring
    simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1]
    change _ - 2 * m * m + m ^ 2 * 1 = _
    ring
  have hR : (∑ i, ∑ j, productWeights μ i j * (f i - f j) ^ 2) =
      2 * (∑ i, μ i * f i ^ 2) - 2 * m ^ 2 := by
    have he (i j : X) : productWeights μ i j * (f i - f j) ^ 2 =
        (μ i * f i ^ 2) * μ j - (2 * (μ i * f i)) * (μ j * f j) +
          μ i * (μ j * f j ^ 2) := by unfold productWeights; ring
    simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1]
    have hs : (∑ i, 2 * (μ i * f i) * m) = 2 * m * m := by
      rw [← sum_mul, ← mul_sum]
    have ht : (∑ i, μ i * ∑ j, μ j * f j ^ 2) = ∑ j, μ j * f j ^ 2 := by
      rw [← sum_mul, h1, one_mul]
    rw [hs, ht]
    ring
  rw [hL, hR]
  ring

theorem variance_small (μ : X → ℝ) (w : X → X → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) (hw : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i j, w i j = w j i) (hrow : ∀ i, ∑ j, w i j = μ i)
    (f : X → ℝ) (hbox : ∀ i, |f i| ≤ 1) {c ε : ℝ} (hc : 0 ≤ c)
    (hex : ∀ s, c * min (cutMass μ s) (cutMass μ (fun i => !s i)) ≤ boundary w s + ε) :
    c * variance μ f ≤ Real.sqrt (2 * energy w f) + 4 * ε := by
  have hv : variance μ f ≤ ∑ i, ∑ j, productWeights μ i j * |f i - f j| := by
    rw [variance_eq_pair μ f h1, sum_div]
    apply sum_le_sum
    intro i _
    rw [sum_div]
    apply sum_le_sum
    intro j _
    have hd : |f i - f j| ≤ 2 := (abs_sub _ _).trans (by linarith [hbox i, hbox j])
    have hh : (f i - f j) ^ 2 / 2 ≤ |f i - f j| := by
      have he := mul_nonneg (abs_nonneg (f i - f j)) (sub_nonneg.mpr hd)
      rw [← sq_abs (f i - f j)]
      nlinarith only [he]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hh (mul_nonneg (hμ i) (hμ j))
  exact (mul_le_mul_of_nonneg_left hv hc).trans
    ((paired_coarea_bound μ w hμ h1 hs f hbox hc hex).trans
      (add_le_add (edge_cauchy μ w f h1 hw hrow) le_rfl))

end Papers.LowTotalDegree.BCSHalting.WeightedAlmostErgodic
