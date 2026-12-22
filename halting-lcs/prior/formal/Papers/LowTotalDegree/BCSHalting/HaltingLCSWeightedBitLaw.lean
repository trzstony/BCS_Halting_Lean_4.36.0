module

public import Papers.LowTotalDegree.BCSHalting.CVYBitBudgets
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic

/-! The actual arbitrary-weight CVY private-draw law in Halting-LCS §2.
The law gives finite probabilities; it is not a claim about executable
rational enumeration or its bit complexity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVY.Weighted

open Finset
open scoped BigOperators

section Expectation

variable {α β : Type} [Fintype α] [Fintype β]

theorem realExpect_mono (p : PMF α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    bitRealExpect p f ≤ bitRealExpect p g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

theorem realExpect_nonneg (p : PMF α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ bitRealExpect p f :=
  sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (h a)

theorem realExpect_add (p : PMF α) (f g : α → ℝ) :
    bitRealExpect p (fun a => f a + g a) = bitRealExpect p f + bitRealExpect p g := by
  simp only [bitRealExpect, mul_add, sum_add_distrib]

theorem realExpect_const_mul (p : PMF α) (c : ℝ) (f : α → ℝ) :
    bitRealExpect p (fun a => c * f a) = c * bitRealExpect p f := by
  unfold bitRealExpect
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by ring

theorem realExpect_mul_const (p : PMF α) (f : α → ℝ) (c : ℝ) :
    bitRealExpect p (fun a => f a * c) = bitRealExpect p f * c := by
  unfold bitRealExpect
  simp only [← mul_assoc, sum_mul]

@[simp]
theorem realExpect_const (p : PMF α) (c : ℝ) :
    bitRealExpect p (fun _ => c) = c := by
  have hmass : (∑ a, p a) = 1 := (tsum_fintype (fun a : α => p a)).symm.trans p.tsum_coe
  have h : (∑ a, (p a).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), hmass, ENNReal.toReal_one]
  simp only [bitRealExpect, ← sum_mul, h, one_mul]

/-- Adjoin an independent uniform draw without changing the first marginal. -/
def withUniform (p : PMF α) (β : Type) [Fintype β] [Nonempty β] : PMF (α × β) :=
  p.bind fun a => (bitUniform β).map fun b => (a, b)

theorem realExpect_withUniform [Nonempty β] (p : PMF α) (f : α × β → ℝ) :
    bitRealExpect (withUniform p β) f = bitRealExpect p (fun a => 𝔼 b : β, f (a, b)) := by
  simp only [withUniform, bitRealExpect_bind, bitRealExpect_map, bitRealExpect_uniform,
    Function.comp_apply]

/-- Inclusion of rational input laws into the exact finite probability model. -/
def rationalLaw (w : α → ℚ≥0) (hw : ∑ a, w a = 1) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (w a : ℝ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by positivity)]
    have h : ∑ a, (w a : ℝ) = 1 := by exact_mod_cast hw
    rw [h, ENNReal.ofReal_one])

theorem rationalLaw_real (w : α → ℚ≥0) (hw : ∑ a, w a = 1) (a : α) :
    (rationalLaw w hw a).toReal = (w a : ℝ) := by
  rw [rationalLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

end Expectation

section Sampler

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m s : ℕ}

/-- The ordinary-line half is uniform; the pointed half draws the given
index, then a uniform direction, including zero. -/
def outerLaw (ξ : PMF (Fin k)) (hm : 0 < m) : PMF (OuterQuestion F k m) :=
  letI := LocalVerifierSampler.line_nonempty (F := F) hm
  (bitUniform Bool).bind fun branch =>
    if branch then (bitUniform (LocalVerifierSampler.Line F m)).map Sum.inl
    else ξ.bind fun i => (bitUniform (Point F m)).map fun v => Sum.inr (i, v)

/-- Sampling before exposing either player's question. Only the outer
pointed-index draw differs from the uniform-index construction. -/
def drawLaw (ξ : PMF (Fin k)) (hm : 0 < m) (hs : 0 < s) : PMF (BitDraw F k m s) :=
  letI := LocalVerifierSampler.line_nonempty (F := F) hs
  (outerLaw ξ hm).bind fun j => (bitUniform Bool).bind fun localTest =>
    if localTest then
      (bitUniform (LocalVerifierSampler.Line F s)).bind fun l =>
      (bitUniform F).map fun u => Sum.inl (j, l, u)
    else
      (probeParameterLaw j).bind fun t =>
        (bitUniform (Point F s)).bind fun z =>
          (bitUniform Bool).bind fun hidden =>
            if hidden then
              (bitUniform (NonzeroParameter F)).map fun u => Sum.inr ((j, t, z), some u)
            else PMF.pure (Sum.inr ((j, t, z), none))

def testLaw (ξ : PMF (Fin k)) (locations : Fin k → Point F m) (hm : 0 < m)
    (hs : 0 < s) : PMF (BitTest F k m s) :=
  (drawLaw ξ hm hs).map (testForDraw locations)

theorem realExpect_outerLaw (ξ : PMF (Fin k)) (hm : 0 < m) (f : OuterQuestion F k m → ℝ) :
    bitRealExpect (outerLaw ξ hm) f =
      ((𝔼 l : LocalVerifierSampler.Line F m, f (.inl l)) +
        bitRealExpect ξ (fun i => 𝔼 v : Point F m, f (.inr (i, v)))) / 2 := by
  rw [outerLaw, bitRealExpect_fair]
  simp [bitRealExpect_bind, bitRealExpect_map, bitRealExpect_uniform, Function.comp_def]

theorem realExpect_drawLaw (ξ : PMF (Fin k)) (hm : 0 < m) (hs : 0 < s)
    (f : BitDraw F k m s → ℝ) :
    bitRealExpect (drawLaw ξ hm hs) f =
      ((𝔼 l : LocalVerifierSampler.Line F m,
          (cvyInnerAverage f (.inl l) + (𝔼 t : F, cvyProbeAverage f (.inl l) t)) / 2) +
        bitRealExpect ξ (fun i => 𝔼 v : Point F m,
          (cvyInnerAverage f (.inr (i, v)) +
            (cvyProbeAverage f (.inr (i, v)) 0 +
              (𝔼 t : NonzeroParameter F, cvyProbeAverage f (.inr (i, v)) t.val)) / 2) / 2)) /
        2 := by
  have hprobe (j : OuterQuestion F k m) (t : F) :
      (𝔼 z : Point F s,
          ((𝔼 u : NonzeroParameter F, f (.inr ((j, t, z), some u))) +
            f (.inr ((j, t, z), none))) / 2) = cvyProbeAverage f j t := by
    unfold cvyProbeAverage cvyHiddenAverage cvyDirectAverage
    simp only [div_eq_mul_inv, ← expect_mul, expect_add_distrib]
  rw [drawLaw, bitRealExpect_bind, realExpect_outerLaw]
  simp only [bitRealExpect_map, bitRealExpect_bind, bitRealExpect_uniform, bitRealExpect_pure,
    bitBoolAverage, ite_true, ite_false, Bool.false_eq_true, Function.comp_apply, hprobe,
    bitRealExpect_probeOrdinary, bitRealExpect_probePointed, cvyInnerAverage]

def branchCosts (ξ : PMF (Fin k)) (f : BitDraw F k m s → ℝ) : CVYBranchCosts where
  ordinaryLine := 𝔼 l : LocalVerifierSampler.Line F m, cvyInnerAverage f (.inl l)
  pointedLine := bitRealExpect ξ (fun i => 𝔼 v : Point F m, cvyInnerAverage f (.inr (i, v)))
  ordinaryHidden := 𝔼 l : LocalVerifierSampler.Line F m, 𝔼 t : F, cvyHiddenAverage f (.inl l) t
  ordinaryDirect := 𝔼 l : LocalVerifierSampler.Line F m, 𝔼 t : F, cvyDirectAverage f (.inl l) t
  pointedNonzeroHidden := bitRealExpect ξ (fun i => 𝔼 v : Point F m, 𝔼 t : NonzeroParameter F,
    cvyHiddenAverage f (.inr (i, v)) t.val)
  pointedNonzeroDirect := bitRealExpect ξ (fun i => 𝔼 v : Point F m, 𝔼 t : NonzeroParameter F,
    cvyDirectAverage f (.inr (i, v)) t.val)
  pointedZeroHidden := bitRealExpect ξ (fun i =>
    𝔼 v : Point F m, cvyHiddenAverage f (.inr (i, v)) 0)
  pointedZeroDirect := bitRealExpect ξ (fun i =>
    𝔼 v : Point F m, cvyDirectAverage f (.inr (i, v)) 0)

theorem branchCosts_mean (ξ : PMF (Fin k)) (hm : 0 < m) (hs : 0 < s)
    (f : BitDraw F k m s → ℝ) :
    (branchCosts ξ f).mean = bitRealExpect (drawLaw ξ hm hs) f := by
  rw [realExpect_drawLaw]
  simp only [CVYBranchCosts.mean, branchCosts, cvyProbeAverage, div_eq_mul_inv,
    ← expect_mul, expect_add_distrib, realExpect_mul_const, realExpect_add]
  ring

/-- The eight exact weighted branch budgets; the constants depend only on
the branch coins and do not involve any individual point mass of ξ. -/
theorem branchCosts_le (ξ : PMF (Fin k)) (f : BitDraw F k m s → ℝ) (hf : ∀ draw, 0 ≤ f draw)
    (hm : 0 < m) (hs : 0 < s) :
    let B := branchCosts ξ f
    let e := bitRealExpect (drawLaw ξ hm hs) f
    B.ordinaryLine ≤ 4 * e ∧ B.pointedLine ≤ 4 * e ∧
      B.ordinaryHidden ≤ 16 * e ∧ B.ordinaryDirect ≤ 16 * e ∧
      B.pointedNonzeroHidden ≤ 16 * e ∧ B.pointedNonzeroDirect ≤ 16 * e ∧
      B.pointedZeroHidden ≤ 16 * e ∧ B.pointedZeroDirect ≤ 16 * e := by
  have h1 : 0 ≤ (branchCosts ξ f).ordinaryLine := by
    unfold branchCosts cvyInnerAverage
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  have h2 : 0 ≤ (branchCosts ξ f).pointedLine := by
    unfold branchCosts cvyInnerAverage
    exact realExpect_nonneg ξ fun _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  have h3 : 0 ≤ (branchCosts ξ f).ordinaryHidden := by
    unfold branchCosts cvyHiddenAverage
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  have h4 : 0 ≤ (branchCosts ξ f).ordinaryDirect := by
    unfold branchCosts cvyDirectAverage
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  have h5 : 0 ≤ (branchCosts ξ f).pointedNonzeroHidden := by
    unfold branchCosts cvyHiddenAverage
    exact realExpect_nonneg ξ fun _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  have h6 : 0 ≤ (branchCosts ξ f).pointedNonzeroDirect := by
    unfold branchCosts cvyDirectAverage
    exact realExpect_nonneg ξ fun _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  have h7 : 0 ≤ (branchCosts ξ f).pointedZeroHidden := by
    unfold branchCosts cvyHiddenAverage
    exact realExpect_nonneg ξ fun _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  have h8 : 0 ≤ (branchCosts ξ f).pointedZeroDirect := by
    unfold branchCosts cvyDirectAverage
    exact realExpect_nonneg ξ fun _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  dsimp only
  rw [← branchCosts_mean ξ hm hs]
  unfold CVYBranchCosts.mean
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [h1, h2, h3, h4, h5, h6, h7, h8]

end Sampler

end Papers.LowTotalDegree.BCSHalting.CVY.Weighted
