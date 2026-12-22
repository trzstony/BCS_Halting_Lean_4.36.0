module

public import Papers.LowTotalDegree.ProjectionPCPSecondLineDecode
public import Papers.LowTotalDegree.ProjectionPCPErrorBudget
import Mathlib.Tactic

/-! Link the two actual line applications through the check-2
polynomial comparison and check-3 point comparison. The second
decoder pays at most 252 K² times the original three-check loss. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldRecovery

open Finset Cslib.Quantum EndToEnd
open BCSHalting LocalVerifierSampler RecoveryDistance
open ProjectionPCPFieldCurves ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFieldScore
open ProjectionPCPFirstLineDecode ProjectionPCPFirstLineAveraged ProjectionPCPFirstCurveAverage
open ProjectionPCPFirstCurveBound ProjectionPCPOuterPointChain ProjectionPCPSecondLineDecode
open ProjectionPCPErrorBudget
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)
local notation "Score" => Job F m ℓ → F → Pt → ℝ

variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)

def rawThirdLoss (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool) : ℝ :=
  curveAverage C (outerReject C S read signs)

def fieldLoss (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool) : ℝ :=
  fieldAverage C (rawLineReject C S) (ProjectionPCPFirstCurveChain.innerReject C S read signs)
    (outerReject C S read signs)

theorem losses_sum (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool) :
    actualFirstLoss C S + rawSecondLoss C S read signs + rawThirdLoss C S read signs =
      3 * fieldLoss C S read signs := by
  unfold actualFirstLoss rawSecondLoss rawThirdLoss fieldLoss fieldAverage
  ring

theorem jobAverage_nonneg (f : Job F m ℓ → ℝ) (hf : ∀ j, 0 ≤ f j) : 0 ≤ jobAverage f := by
  unfold jobAverage
  exact div_nonneg (add_nonneg (expect_nonneg fun l _ => hf (.inl l))
    (expect_nonneg fun j _ => expect_nonneg fun w _ => hf (.inr (j, w)))) (by norm_num)

theorem loss_nonneg (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool) :
    0 ≤ actualFirstLoss C S ∧ 0 ≤ rawSecondLoss C S read signs ∧
      0 ≤ rawThirdLoss C S read signs := by
  unfold actualFirstLoss rawSecondLoss rawThirdLoss lineAverage innerAverage curveAverage
  exact ⟨jobAverage_nonneg _ fun _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => prob_nonneg S.positive _ _ _,
    jobAverage_nonneg _ fun _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        prob_nonneg S.positive _ _ _,
    jobAverage_nonneg _ fun _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => prob_nonneg S.positive _ _ _⟩

theorem curveAverage_add (f g : Score) :
    curveAverage C (fun j t w => f j t w + g j t w) = curveAverage C f + curveAverage C g := by
  unfold curveAverage jobAverage
  simp only [Finset.expect_add_distrib]
  ring

theorem curveAverage_job (hq : 4 < Fintype.card F) (f : Job F m ℓ → ℝ) :
    curveAverage (s := s) C (fun j _ _ => f j) = jobAverage f := by
  unfold curveAverage
  apply congrArg jobAverage
  funext j
  simp_rw [Fintype.expect_const, Finset.expect_const (outer_nonempty C hq j)]

def outerPointError (P : Job F m ℓ → POVM (Pt → F) ι) : ℝ :=
  curveAverage (s := s) C fun j t _ =>
    MixedBlock.prob S.state (P j) (outerBob S (outerPoint C j t)) (fun f b => f (moment s t) ≠ b)

theorem outerPointError_le (hq : 4 < Fintype.card F)
    (P : Job F m ℓ → POVM (Pt → F) ι) (Q : Job F m ℓ → POVM (Pt → F) κ)
    (hQ : ∀ j g, g ∉ code F s s → (Q j).effect g = 0)
    (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool) :
    outerPointError C S P ≤ 3 * (jobAverage (pairError S P Q) +
      curvePolynomialError C S Q + rawThirdLoss C S read signs) := by
  have h := curveAverage_mono C (fun j t w => outer_point_chain C S P Q hQ read signs j t w)
  rw [curveAverage_scale, curveAverage_add, curveAverage_add, curveAverage_job C hq] at h
  exact h

theorem lineLoss_le_twice_outerPointError (P : Job F m ℓ → POVM (Pt → F) ι) :
    actualOuterLineLoss C S P ≤ 2 * outerPointError C S P := by
  unfold outerPointError curveAverage jobAverage
  simp_rw [Fintype.expect_const]
  let f (j : Job F m ℓ) (t : F) :=
    MixedBlock.prob S.state (P j) (outerBob S (outerPoint C j t)) (fun a b => a (moment s t) ≠ b)
  change actualOuterLineLoss C S P ≤ 2 * ((actualOuterLineLoss C S P +
    𝔼 j : Fin ℓ, 𝔼 w : Fin m → F, 𝔼 t ∈ outerParameters C (.inr (j, w)), f (.inr (j, w)) t) / 2)
  have h0 : 0 ≤ (𝔼 j : Fin ℓ, 𝔼 w : Fin m → F,
      𝔼 t ∈ outerParameters C (.inr (j, w)), f (.inr (j, w)) t) :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      prob_nonneg S.positive _ _ _
  linarith only [h0]

theorem outer_recovery_of_first (hm : 1 ≤ m) (hq : 4 < Fintype.card F)
    (hOuterSize : 3200 * (outerDegree s + 1) ≤ Fintype.card F)
    (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (P : Job F m ℓ → POVM (Pt → F) ι) (Q : Job F m ℓ → POVM (Pt → F) κ)
    (hP : ∀ j g, g ∉ code F s s → (P j).effect g = 0)
    (hQ : ∀ j g, g ∉ code F s s → (Q j).effect g = 0)
    (hPair : jobAverage (pairError S P Q) ≤ sharpBlockConstant 100 * actualFirstLoss C S)
    (hPoly : curvePolynomialError C S Q ≤
      6 * (rawSecondLoss C S read signs + 2 * sharpBlockConstant 100 * actualFirstLoss C S)) :
    outerPointError C S P ≤ 126 * sharpBlockConstant 100 * fieldLoss C S read signs ∧
      MixedBlock.ThreeBounds S.state (code F m (outerDegree s)) lineLaw
        (outerLeft C P) (outerBob S) (sharpBlockConstant 100)
        (252 * sharpBlockConstant 100 * fieldLoss C S read signs) := by
  have hK : 1 ≤ sharpBlockConstant 100 := by norm_num [sharpBlockConstant]
  obtain ⟨h₁, h₂, h₃⟩ := loss_nonneg C S read signs
  have hSum := losses_sum C S read signs
  have hE : 0 ≤ fieldLoss C S read signs := by linarith only [hSum, h₁, h₂, h₃]
  obtain ⟨hb₁, hb₂, _⟩ := inner_field_budget hK hE h₁ h₂ h₃ hSum
  have hCross := outerPointError_le C S hq P Q hQ read signs
  have hCross' : outerPointError C S P ≤ 126 * sharpBlockConstant 100 * fieldLoss C S read signs :=
    hCross.trans (by linarith only [hPair, hPoly.trans hb₁, hb₂])
  have hLine :
      actualOuterLineLoss C S P ≤ 252 * sharpBlockConstant 100 * fieldLoss C S read signs :=
    (lineLoss_le_twice_outerPointError C S P).trans (by linarith only [hCross'])
  obtain ⟨A, B, ha, hb, haCode, hbCode, hPoint, hPair', hWhole⟩ :=
    decode_second_line C S P hm hOuterSize hP
  have hBound := mul_le_mul_of_nonneg_left hLine (zero_le_one.trans hK)
  exact ⟨hCross', A, B, ha, hb, haCode, hbCode,
    hPoint.trans hBound, hPair'.trans hBound, hWhole.trans hBound⟩

theorem exists_outer_recovery (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hInnerSize : 3200 * (s + 1) ≤ Fintype.card F)
    (hOuterSize : 3200 * (outerDegree s + 1) ≤ Fintype.card F)
    (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool) :
    ∃ P : Job F m ℓ → POVM (Pt → F) ι,
      outerPointError C S P ≤ 126 * sharpBlockConstant 100 * fieldLoss C S read signs ∧
      MixedBlock.ThreeBounds S.state (code F m (outerDegree s)) lineLaw
        (outerLeft C P) (outerBob S) (sharpBlockConstant 100)
        (252 * sharpBlockConstant 100 * fieldLoss C S read signs) := by
  obtain ⟨P, Q, _, _, hP, hQ, _, hPair, hPoly⟩ :=
    curve_polynomial_bound C S hs hInnerSize read signs
  exact ⟨P, outer_recovery_of_first C S hm (by omega) hOuterSize read signs P Q hP hQ hPair hPoly⟩

end Papers.LowTotalDegree.ProjectionPCPFieldRecovery
