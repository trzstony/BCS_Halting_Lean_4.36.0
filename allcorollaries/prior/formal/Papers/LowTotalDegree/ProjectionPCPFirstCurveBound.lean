module

public import Papers.LowTotalDegree.ProjectionPCPFirstCurveAverage
public import Papers.LowTotalDegree.ProjectionPCPFirstCurveCollision
import Mathlib.Tactic

/-! The first polynomial recovery estimate from the revised proof:
under the actual check-2 curve law, Alice's univariate answer disagrees
with Bob's job decoder restricted to the curve with probability at
most 6(e₂ + 2K e₁). -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFirstCurveBound

open BCSHalting
open Cslib.Quantum Finset Polynomial EndToEnd
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFirstLineDecode ProjectionPCPFirstLineAveraged
open ProjectionPCPFirstCurveChain ProjectionPCPFirstCurveAverage ProjectionPCPFirstCurveCollision
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)
local notation "Score" => Job F m ℓ → F → Pt → ℝ

variable (C : Config F m ℓ q)

theorem curveAverage_mono {f g : Score} (h : ∀ j t w, f j t w ≤ g j t w) :
    curveAverage C f ≤ curveAverage C g := by
  unfold curveAverage
  apply jobAverage_mono
  intro j
  simp only [Finset.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun t _ => ?_
  exact div_le_div_of_nonneg_right (sum_le_sum fun w _ => h j t w) (by positivity)

theorem curveAverage_scale (k : ℝ) (f : Score) :
    curveAverage C (fun j t w => k * f j t w) = k * curveAverage C f := by
  unfold curveAverage jobAverage
  simp only [← Finset.mul_expect]
  ring

variable (S : Strategy F m ℓ s ι κ)

def curvePolynomialError (Q : Job F m ℓ → POVM (Pt → F) κ) : ℝ :=
  curveAverage C (fun j t w => MixedBlock.prob S.state (curveAlice C S j t w) (Q j)
    (fun a g => decodeAnswer a ≠ restricted C j t w g))

theorem curve_polynomial_bound (hs : 1 ≤ s) (hSz : 3200 * (s + 1) ≤ Fintype.card F)
    (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool) :
    ∃ (P : Job F m ℓ → POVM (Pt → F) ι) (Q : Job F m ℓ → POVM (Pt → F) κ),
      (∀ j, IsProjPOVM (P j)) ∧ (∀ j, IsProjPOVM (Q j)) ∧
      (∀ j p, p ∉ code F s s → (P j).effect p = 0) ∧
      (∀ j p, p ∉ code F s s → (Q j).effect p = 0) ∧
      jobAverage (pointError S P) ≤ sharpBlockConstant 100 * actualFirstLoss C S ∧
      jobAverage (pairError S P Q) ≤ sharpBlockConstant 100 * actualFirstLoss C S ∧
      curvePolynomialError C S Q ≤
        6 * (rawSecondLoss C S read signs + 2 * sharpBlockConstant 100 * actualFirstLoss C S) := by
  obtain ⟨P, Q, hP, hQ, hPcode, hQcode, hPoint, hPair⟩ := exists_first_decoders C S hs hSz
  refine ⟨P, Q, hP, hQ, hPcode, hQcode, hPoint, hPair, ?_⟩
  have hRoom : 8 * s + 4 ≤ Fintype.card F := by omega
  have hCard : 4 < Fintype.card F := by omega
  have hColl := curveAverage_mono C
    (fun j t w => inner_curve_collision C S Q hQcode hRoom (by omega) j t w)
  rw [curveAverage_scale] at hColl
  change curvePolynomialError C S Q ≤ 2 * innerAverage C (curvePointLoss C S Q) at hColl
  have hChain := curve_point_average_le C S hCard P Q read signs
  linarith only [hColl, hChain, hPoint, hPair]

end Papers.LowTotalDegree.ProjectionPCPFirstCurveBound
