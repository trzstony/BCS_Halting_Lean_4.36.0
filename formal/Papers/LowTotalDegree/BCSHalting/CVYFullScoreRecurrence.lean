module

public import Papers.LowTotalDegree.BCSHalting.CVYFullWalkToSpectral
public import Papers.LowTotalDegree.BCSHalting.CVYFullRetainedScore
public import Papers.LowTotalDegree.BCSHalting.CVYFullComplementNormalizedScore
public import Papers.LowTotalDegree.BCSHalting.CVYFullRepresentationJoin
public import Papers.LowTotalDegree.BCSHalting.CVYFullFiniteAttainment
public import Papers.LowTotalDegree.BCSHalting.CVYFullCutScoreAverage
import Mathlib.Tactic

/-! Choose one attained ambient representation for the entire finite CVY
recurrence. Its candidates are the two-corner constructions at the finitely
many depths and Boolean cut profiles. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullScoreRecurrence

open Matrix Finset Round Cslib CVYFullWordWalk CVYFullWalkEffects CVYFullLabelEnergy
open CVYFullMatrixPoincare CVYFullMatrixWalkEnergy CVYFullWalkToSpectral CVYFullSpectralAmbientSlice
open CVYFullRetainedScore CVYFullComplementNormalizedScore CVYFullRepresentationJoin
open CVYFullFiniteAttainment CVYFullCutScoreAverage CVYFullSpectralAveraging
open CVYFullSpectralThreshold
open CVYFullSurplusAbsorption CVYFullRelatorAveraging CVYFullHermitianDefects
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder BigOperators

variable {n S R F I K : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable [Fintype S] [DecidableEq S] [Nonempty S] [Fintype R]
variable [Field F] [Algebra (ZMod 2) F] [Finite F] [CharP F 2]
local notation "M" => Matrix n n ℂ
local notation "MatEval" => (eval (A := unitary M))
local notation "m" => (Fintype.card S : ℝ)
local notation "D" => (Fintype.card n : ℝ)
local notation "Rep" => (Multiplicative F →* unitary M)

def squareRate (U : S → unitary M) : ℝ :=
  (∑ s, tau (1 - hermPart (U s) * hermPart (U s))) / m

def cutLeak (U : S → unitary M) (μ : S → ℝ) (P : M) : ℝ :=
  ∑ s, μ s * normSq ((1 - P) * (U s : M) * P)

def cutRel (U : S → unitary M) (words : R → Word S) (ν : R → ℝ) (P : M) : ℝ :=
  ∑ r, ν r * normSq (((MatEval U (words r) : M) - 1) * P)

omit [Nonempty n] [DecidableEq S] [Nonempty S] in
theorem cutLeak_nonneg (U : S → unitary M) (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s) (P : M) :
    0 ≤ cutLeak U μ P :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hμ s) (by dsimp [normSq]; positivity)

omit [Nonempty S] in
theorem tau_complement (P : M) : tau (1 - P) = 1 - tau P := by
  simp only [tau, Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re,
    sub_div, div_self (by positivity : D ≠ 0)]

set_option maxHeartbeats 1050000 in
-- Add the exact retained and complementary estimates on the same ambient normalization.
theorem pointwise_score (gen : S ↪ F) (hgen : ∀ s, gen s ≠ 0)
    (U : S → unitary M) (P : M) (hP : IsProj P)
    (words : R → Word S) (μ : S → ℝ) (ν : R → ℝ) (hν : ∀ r, 0 ≤ ν r)
    (L : ℕ) (hL : ∀ r, (words r).length ≤ L) (hUnif : ∀ s, 1 / m ≤ 2 * μ s)
    (hDom : ∀ s, (∑ r, ν r * (occurrences s (words r) : ℝ)) ≤ 2 * (L : ℝ) * μ s)
    (C₁ : ℝ) (hC : 0 ≤ C₁) (hBase : BaseBound gen words ν C₁) :
    ∃ π : Rep, (1 - 1 / (2 * m)) * tau P + (1 / (2 * m)) * (1 - squareRate U) -
      ((4 + 2 * (1 / (2 * m)) + 8 * C₁ * (L : ℝ)^2) * cutLeak U μ P +
        2 * C₁ * cutRel U words ν P) ≤ score gen U π := by
  obtain ⟨J, πP, hJ, hJP, hRet⟩ :=
    retained_score gen U P hP words μ ν hν L hL hUnif hDom C₁ hC hBase
  obtain ⟨K₀, πQ, hK, hKQ, hComp⟩ := complement_score_gamma gen hgen U P hP μ hUnif
  let π := join P hP J K₀ hJ hK hJP hKQ πP πQ
  refine ⟨π, ?_⟩
  unfold π
  rw [score_join]
  let γ : ℝ := 1 / (2 * m)
  let ell := cutLeak U μ P
  let z := cutRel U words ν P
  change tau P - (4 * ell + C₁ * (2 * z + 8 * (L : ℝ)^2 * ell)) ≤ _ at hRet
  change γ * (tau (1 - P) - squareRate U - 2 * ell) ≤ _ at hComp
  rw [tau_complement] at hComp
  dsimp only [γ, ell, z] at hRet hComp
  linarith only [hRet, hComp]

variable [Fintype I] [Nonempty I] [Fintype K] [Nonempty K] [DecidableEq R]

set_option maxHeartbeats 1500000 in
-- One finite maximizing candidate dominates every weighted cut at every required depth.
theorem common_score_recurrence (gen : S ↪ F) (hgen : ∀ s, gen s ≠ 0)
    (U : S → unitary M) (G : RotationMap I K) (label : I → S ⊕ R)
    (words : R → Word S) (μ : S → ℝ) (ν : R → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (hμ₁ : ∑ s, μ s = 1) (hν : ∀ r, 0 ≤ ν r)
    (hWeights : ∀ t, t.elim μ ν ≤ (4 / (Fintype.card I : ℝ)) * countWeight label t)
    (L : ℕ) (hL : ∀ r, (words r).length ≤ L) (hUnif : ∀ s, 1 / m ≤ 2 * μ s)
    (hDom : ∀ s, (∑ r, ν r * (occurrences s (words r) : ℝ)) ≤ 2 * (L : ℝ) * μ s)
    (C₁ : ℝ) (hC : 0 ≤ C₁) (hBase : BaseBound gen words ν C₁)
    (g : ℝ) (hg : 0 < g) (hGap : G.spectralExpansion ≤ 1 - g) (N : ℕ) :
    let V := fun i => labelOperator U (fun r => MatEval U (words r)) (label i)
    let e := defect G V
    let γ := 1 / (2 * m)
    let B := recurrenceCoefficient C₁ L g
    ∃ π : Rep, ∀ j < N,
      1 - score gen U π ≤ (1 - γ) * e j + γ * squareRate U + B * (e (j + 1) - e j) := by
  dsimp only
  let Vr (r : R) := MatEval U (words r)
  let V := fun i => labelOperator U Vr (label i)
  let X := iterate G V
  let A (j : ℕ) := mean (X j)
  let γ : ℝ := 1 / (2 * m)
  let u := squareRate U
  let C₀ := 128 + 256 / g
  let C := absorbCoefficient C₁ L C₀
  let B := recurrenceCoefficient C₁ L g
  let e := defect G V
  have hσ (j : ℕ) := spectral_energy G label U Vr μ ν hWeights g hg hGap j
  let P (j : ℕ) (a : Sample n) := projection (hσ j).1.isHermitian a
  let req (j : ℕ) (a : Sample n) :=
    (1 - γ) * tau (P j a) + γ * (1 - u) -
      ((4 + 2 * γ + 8 * C₁ * (L : ℝ)^2) * cutLeak U μ (P j a) +
        2 * C₁ * cutRel U words ν (P j a))
  have hChoice (b : Fin N × Sample n) : ∃ π : Rep, req b.1 b.2 ≤ score gen U π := by
    have hp : IsProj (P b.1 b.2) := projection_isProj (hσ b.1).1.isHermitian b.2
    exact pointwise_score gen hgen U (P b.1 b.2) hp words μ ν hν L hL hUnif hDom C₁ hC hBase
  choose chooseRep hchoose using hChoice
  obtain ⟨π, _, hopt⟩ := finite_domination (score gen U) chooseRep 1
  refine ⟨π, ?_⟩
  intro j hj
  let E := walkEnergy G V (X j) / D
  let v := variance (X j) / D
  let h := hmass G V j
  let W := tau (A j * A j * (1 - A j * A j))
  let Egen := ∑ s, μ s * normSq (A j * (U s : M) - (U s : M) * A j)
  let Erel := ∑ r, ν r * normSq (((Vr r : M) - 1) * A j)
  obtain ⟨hA, hCap, hE, hDrop, hVar, hVEq, hBoth⟩ := hσ j
  change Egen + Erel ≤ C₀ * E at hBoth
  obtain ⟨law⟩ := law_exists (A j) hA hCap
  have hW : 0 ≤ W := W_nonneg (A j) hA hCap
  have hg₀ : 0 ≤ γ := by dsimp [γ]; positivity
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (Fintype.card_pos (α := S))
  have hg₁ : γ ≤ 1 / 2 := by
    dsimp [γ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have ht : (∑ a, law.mass a * tau (P j a)) = h - v + W := by
    have ht' := trace_mean_normalized hA.isHermitian law
    change (∑ a, law.mass a * tau (P j a)) = tau (A j * A j) + W at ht'
    rw [ht']
    change v = h - tau (A j * A j) at hVEq
    linarith only [hVEq]
  have hGenNonneg : 0 ≤ Egen :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hμ s) (by dsimp [normSq]; positivity)
  have hRelNonneg : 0 ≤ Erel :=
    Finset.sum_nonneg fun r _ => mul_nonneg (hν r) (by dsimp [normSq]; positivity)
  have hEll : (∑ a, law.mass a * cutLeak U μ (P j a)) ≤ 4 * √C₀ * √(W * E) + 4 * C₀ * E := by
    have hAvg := generator_average (A j) hA hCap law U μ hμ hμ₁
    exact hAvg.trans (leakage_at_total_energy W Egen E C₀ hW hE (by linarith) hC₀)
  have hZ : (∑ a, law.mass a * cutRel U words ν (P j a)) ≤ 2 * C₀ * E := by
    have hAvg := relator_average hA.isHermitian law (fun r => (Vr r : M) - 1) ν hν
    have hh : Erel ≤ C₀ * E := by linarith
    exact hAvg.trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq (by ring))
  have hLocal (a : Sample n) : req j a ≤ score gen U π :=
    (hchoose (⟨j, hj⟩, a)).trans (hopt (⟨j, hj⟩, a))
  have hScore : (1 - γ) * (h - v + W) + γ * (1 - u) - C * (E + √(W * E)) ≤ score gen U π :=
    cut_score_average law.mass (fun a => tau (P j a)) (fun a => cutLeak U μ (P j a))
      (fun a => cutRel U words ν (P j a)) (score gen U π) h v W u E γ L C₀ C₁
      law.nonneg law.total (fun a => cutLeak_nonneg U μ hμ (P j a)) hg₁ hE hC₀ hC ht hEll hZ hLocal
  have hB : 2 ≤ B := by
    dsimp [B, recurrenceCoefficient]
    have hCp : 0 ≤ C := by dsimp [C, absorbCoefficient, leakageCoefficient, C₀]; positivity
    change 2 ≤ 2 + 4 / g + C + C ^ 2 / 2
    have hn : 0 ≤ 4 / g + C + C ^ 2 / 2 := by positivity
    linarith only [hn]
  have hBsum : (1 - γ) * (4 / g) + C + C ^ 2 / 2 ≤ B := by
    change _ ≤ 2 + 4 / g + C + C ^ 2 / 2
    nlinarith only [mul_nonneg hg₀ (show 0 ≤ 4 / g by positivity)]
  exact recurrence_of_score (score gen U π) h v W u E (e (j + 1) - e j) γ (4 / g) C B
    hg₀ hg₁ hW hE hDrop hVar hB hBsum hScore

end Papers.LowTotalDegree.BCSHalting.CVYFullScoreRecurrence
