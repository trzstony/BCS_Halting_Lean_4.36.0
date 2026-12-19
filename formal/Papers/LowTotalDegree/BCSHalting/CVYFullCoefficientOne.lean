module

public import Papers.LowTotalDegree.BCSHalting.CVYFullScoreRecurrence
public import Papers.LowTotalDegree.BCSHalting.CVYFullTerminalDefect
public import Papers.LowTotalDegree.BCSHalting.CVYFullLabelLaw
import Mathlib.Tactic

/-! Coefficient one for the actual deduplicated, full-support word law.
The law is fixed from the bounded-length input presentation and is
independent of the input unitaries and matrix dimension. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullCoefficientOne

open Matrix Finset Cslib CVYFullWordWalk CVYFullRetainedScore CVYFullRepresentationJoin
open CVYFullScoreRecurrence CVYFullFiniteAttainment CVYFullTerminalSupport CVYFullTerminalDefect
open CVYFullWalkToSpectral CVYFullLabelEnergy CVYFullSpectralAmbientSlice CVYFullCutScoreAverage
open CVYFullRelatorAveraging CVYFullLabelLaw
open scoped Matrix.Norms.Frobenius

variable {n S R F I K : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype R] [DecidableEq R]
local notation "M" => Matrix n n ℂ
local notation "MatEval" => (eval (A := unitary M))
local notation "m" => (Fintype.card S : ℝ)

def mixProbability : ℝ := 2 * (1 / (2 * m)) / 3

def scale (C₁ : ℝ) (L : ℕ) : ℕ := ⌈2 * recurrenceCoefficient C₁ L (1 / 360000)⌉₊

omit [DecidableEq S] [Nonempty S] [Fintype S] [Fintype R] [DecidableEq R] in
theorem recurrence_coefficient_ge_two (C₁ L g : ℝ) (hC : 0 ≤ C₁) (hg : 0 < g) :
    2 ≤ recurrenceCoefficient C₁ L g := by
  let C := absorbCoefficient C₁ L (128 + 256 / g)
  have hC₀ : 0 ≤ C := by dsimp [C, absorbCoefficient, leakageCoefficient]; positivity
  have hh : 0 ≤ 4 / g + C + C^2 / 2 := by positivity
  change 2 ≤ 2 + 4 / g + C + C^2 / 2
  linarith only [hh]

set_option maxHeartbeats 1300000 in
-- Apply the finite attained recurrence, then the exact word-defect identities.
theorem coefficient_one_of_walk [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
    [Field F] [Algebra (ZMod 2) F] [Finite F] [CharP F 2]
    (gen : S ↪ F) (hgen : ∀ s, gen s ≠ 0) (U : S → unitary M)
    (G : RotationMap I K) (label : I → S ⊕ R)
    (words : R → Word S) (μ : S → ℝ) (ν : R → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (hμ₁ : ∑ s, μ s = 1) (hν : ∀ r, 0 ≤ ν r)
    (hWeights : ∀ t, t.elim μ ν ≤ (4 / (Fintype.card I : ℝ)) * countWeight label t)
    (L : ℕ) (hL : ∀ r, (words r).length ≤ L) (hUnif : ∀ s, 1 / m ≤ 2 * μ s)
    (hDom : ∀ s, (∑ r, ν r * (occurrences s (words r) : ℝ)) ≤ 2 * (L : ℝ) * μ s)
    (C₁ : ℝ) (hC : 0 ≤ C₁) (hBase : BaseBound gen words ν C₁)
    (g : ℝ) (hg : 0 < g) (hGap : G.spectralExpansion ≤ 1 - g)
    (k₀ : ℕ) (hk₀ : 2 * recurrenceCoefficient C₁ L g ≤ (k₀ : ℝ)) (s₀ : S) :
    let j := CVY.terminalDepth k₀ (Fintype.card S)
    ∃ π : Multiplicative F →* unitary M,
      (∑ s, normSq ((U s : M) - (π (Multiplicative.ofAdd (gen s)) : M))) / m ≤
        ∑ w ∈ terminalSupport G label words s₀ j,
          wordMass G label words s₀ (mixProbability (S := S)) j w *
            normSq ((MatEval U w : M) - 1) := by
  dsimp only
  let j := CVY.terminalDepth k₀ (Fintype.card S)
  let γ : ℝ := 1 / (2 * m)
  let p := mixProbability (S := S)
  let B := recurrenceCoefficient C₁ L g
  let V := fun i => labelOperator U (fun r => MatEval U (words r)) (label i)
  let e := defect G V
  let u := squareLoss U
  obtain ⟨π, hRec⟩ := common_score_recurrence gen hgen U G label words μ ν hμ hμ₁ hν
    hWeights L hL hUnif hDom C₁ hC hBase g hg hGap j
  let d := 1 - score gen U π
  have hDistance := score_distance gen U π
  have hd : 0 ≤ d := by
    have hh : 0 ≤ (∑ s, normSq ((U s : M) - (π (Multiplicative.ofAdd (gen s)) : M))) / m :=
      div_nonneg (Finset.sum_nonneg fun s _ => by dsimp [normSq]; positivity) (by positivity)
    rw [hDistance] at hh
    change 0 ≤ 2 * d at hh
    linarith only [hh]
  have hp₁ : p ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Fintype.card_pos (α := S))
    have hh : γ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    change 2 * γ / 3 ≤ 1
    linarith only [hh]
  have hTerm := terminal_of_prefix e d u B k₀ (Fintype.card S)
    (recurrence_coefficient_ge_two C₁ L g hC hg) hk₀ Fintype.card_pos hd (square_loss_nonneg U)
    (defect_zero G V) hRec
  have hDef := terminal_defect_ge U G label words s₀ j p hp₁
  change p * (4 * u) + (1 - p) * (2 * e j) ≤ _ at hDef
  refine ⟨π, ?_⟩
  rw [hDistance]
  change 2 * d ≤ _
  refine le_trans ?_ hDef
  change d ≤ (1 - p) * e j + 4 * γ / 3 * u at hTerm
  have hpEq : p = 2 * γ / 3 := rfl
  rw [hpEq] at hTerm ⊢
  nlinarith only [hTerm]

end Papers.LowTotalDegree.BCSHalting.CVYFullCoefficientOne
