module

public import Papers.LowTotalDegree.ProjectionPCPFirstLineDecode
import Mathlib.Tactic

/-! Choose the two projective polynomial measurements for each job
alone. Both errors average under exactly the job law in field check 1,
without conditioning on the later curve, parameter, or noise. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFirstLineAveraged

open Matrix Finset Cslib.Quantum EndToEnd
open BCSHalting LocalVerifierSampler
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFirstLineDecode
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)

theorem jobAverage_mono {f g : Job F m ℓ → ℝ} (h : ∀ j, f j ≤ g j) :
    jobAverage f ≤ jobAverage g := by
  have hL : (𝔼 l : Line F m, f (.inl l)) ≤ 𝔼 l : Line F m, g (.inl l) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (sum_le_sum fun l _ => h (.inl l)) (by positivity)
  have hR : (𝔼 i : Fin ℓ, 𝔼 w : Fin m → F, f (.inr (i, w))) ≤
      𝔼 i : Fin ℓ, 𝔼 w : Fin m → F, g (.inr (i, w)) := by
    simp only [Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun i _ => ?_
    exact div_le_div_of_nonneg_right (sum_le_sum fun w _ => h (.inr (i, w))) (by positivity)
  unfold jobAverage
  linarith only [hL, hR]

theorem jobAverage_scale (c : ℝ) (f : Job F m ℓ → ℝ) :
    jobAverage (fun j => c * f j) = c * jobAverage f := by
  simp only [jobAverage, ← Finset.mul_expect]
  ring

variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)

def actualFirstLoss : ℝ :=
  lineAverage fun j l t => rawLineReject C S j l t

def pointError (P : Job F m ℓ → POVM (Pt → F) ι) (j : Job F m ℓ) : ℝ :=
  (∑ z : Pt, MixedBlock.prob S.state (P j) (rightPoint S j z) (fun u y => u z ≠ y)) /
    Fintype.card Pt

def pairError (P : Job F m ℓ → POVM (Pt → F) ι) (Q : Job F m ℓ → POVM (Pt → F) κ)
    (j : Job F m ℓ) : ℝ :=
  MixedBlock.prob S.state (P j) (Q j) (fun a b => a ≠ b)

theorem exists_first_decoders (hs : 1 ≤ s) (hn : 3200 * (s + 1) ≤ Fintype.card F) :
    ∃ (P : Job F m ℓ → POVM (Pt → F) ι) (Q : Job F m ℓ → POVM (Pt → F) κ),
      (∀ j, IsProjPOVM (P j)) ∧ (∀ j, IsProjPOVM (Q j)) ∧
      (∀ j p, p ∉ code F s s → (P j).effect p = 0) ∧
      (∀ j p, p ∉ code F s s → (Q j).effect p = 0) ∧
      jobAverage (pointError S P) ≤ sharpBlockConstant 100 * actualFirstLoss C S ∧
      jobAverage (pairError S P Q) ≤ sharpBlockConstant 100 * actualFirstLoss C S := by
  have hAll (j : Job F m ℓ) := decode_first_line C S hs hn j
  unfold MixedBlock.ThreeBounds at hAll
  choose P Q hP hQ hPlaw hQlaw hPoint hPair hWhole using hAll
  refine ⟨P, Q, hP, hQ, hPlaw, hQlaw, ?_, ?_⟩
  · rw [actualFirstLoss, lineAverage, ← jobAverage_scale]
    exact jobAverage_mono fun j => by simpa only [pointError, Finset.sum_div] using hPoint j
  · rw [actualFirstLoss, lineAverage, ← jobAverage_scale]
    exact jobAverage_mono hPair

end Papers.LowTotalDegree.ProjectionPCPFirstLineAveraged
