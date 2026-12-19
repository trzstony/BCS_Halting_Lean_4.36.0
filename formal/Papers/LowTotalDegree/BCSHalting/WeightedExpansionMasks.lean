module
public import Papers.LowTotalDegree.BCSHalting.WeightedApproxFixed
public import Papers.LowTotalDegree.BCSHalting.WeightedCutIteration
public import Papers.LowTotalDegree.BCSHalting.WeightedCutGlobal
import Mathlib.Tactic

/-! Convert the exact finite expansion predicate returned by the
partition algorithm into the Boolean cut premise for the held walk. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedExpansionMasks
open Finset Filter WeightedCutGreedy WeightedCutIteration WeightedCutGlobal
open WeightedAlmostErgodic WeightedCutBoundary HeldRestrictedKernel
open scoped BigOperators Topology
variable {X : Type} [Fintype X] [DecidableEq X]

theorem cutMass_bits (μ : X → ℝ) (B : Finset X) : cutMass μ (cutBits B) = mass μ B := by
  simp only [cutMass, mass, cutBits, decide_eq_true_eq]
  rw [← sum_filter]
  congr 1
  ext x
  simp

theorem bits_filter (s : X → Bool) : cutBits (univ.filter (fun i => s i = true)) = s := by
  funext i
  cases hi : s i <;> simp [cutBits, hi]

theorem expand_masks (μ : X → ℝ) (w : X → X → ℝ) (B : Finset X) (c : ℝ)
    (h : Expands μ (fun F => boundary w (cutBits F)) c B)
    (t : X → Bool) (hsub : ∀ x, t x = true → cutBits B x = true)
    (ht : 0 < cutMass μ t) (hs : cutMass μ t ≤ cutMass μ (cutBits B) / 2) :
    c * cutMass μ t ≤ boundary w t := by
  let T := univ.filter (fun i => t i = true)
  have hb : cutBits T = t := bits_filter t
  have hTB : T ⊆ B := by
    intro x hx
    exact of_decide_eq_true (hsub x (mem_filter.mp hx).2)
  simp only [← hb, cutMass_bits] at ht hs
  simpa only [← hb, cutMass_bits] using h T hTB ht hs

theorem variance_tendsto_of_expands (l : Filter ℕ) (X : ℕ → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (μ : (i : ℕ) → X i → ℝ) (w : (i : ℕ) → X i → X i → ℝ)
    (B : (i : ℕ) → Finset (X i)) (f : (i : ℕ) → X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hw : ∀ i x y, 0 ≤ w i x y)
    (hs : ∀ i x y, w i x y = w i y x) (hrow : ∀ i x, ∑ y, w i x y = μ i x)
    (hB : ∀ i, 0 < mass (μ i) (B i)) (hf : ∀ i x, |f i x| ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hex : ∀ i, Expands (μ i) (fun T => boundary (w i) (cutBits T)) c (B i))
    (hExit : Tendsto (fun i => boundary (w i) (cutBits (B i)) / mass (μ i) (B i)) l (𝓝 0))
    (hstep : Tendsto (fun i => ∑ x, restrMass (μ i) (cutBits (B i)) x *
      (f i x - WeightedApproxFixed.applyWalk (restrMass (μ i) (cutBits (B i)))
        (heldWeight (μ i) (w i) (cutBits (B i))) (f i) x) ^ 2) l (𝓝 0)) :
    Tendsto (fun i => variance (restrMass (μ i) (cutBits (B i))) (f i)) l (𝓝 0) := by
  exact WeightedApproxFixed.tendsto_variance_of_held_residual l X μ w (fun i => cutBits (B i))
    f hμ hw hs hrow (fun i => by simpa only [cutMass_bits] using hB i) hf hc
    (fun i => expand_masks (μ i) (w i) (B i) c (hex i))
    (by simpa only [cutMass_bits] using hExit) hstep

end Papers.LowTotalDegree.BCSHalting.WeightedExpansionMasks
