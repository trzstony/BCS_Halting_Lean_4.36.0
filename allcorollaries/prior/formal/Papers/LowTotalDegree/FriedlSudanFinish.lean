module

public import Papers.LowTotalDegree.ExactLine
public import Papers.LowTotalDegree.FriedlSudanReduction
public import Papers.LowTotalDegree.MixedBlockSoundness
import Mathlib.Tactic

/-! Turning a geometric one-step agreement estimate into the classical decoding theorem. -/

@[expose] public section

namespace Papers.LowTotalDegree.FriedlSudanProof

open Finset EndToEnd TracialSignDecoding

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

local notation "W" => (Fin m → F) → F
local notation "C" => code F m d
local notation "hC" => EndToEnd.code_nonempty (F := F) (m := m) d

/-- The sole one-step assertion needed from the finite-field geometry. -/
def HalvingStep (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) : Prop :=
  ∀ f : (Fin m → F) → F, 0 < bestLoss (code F m d) (EndToEnd.code_nonempty d) lineLaw f →
    bestLoss (code F m d) (EndToEnd.code_nonempty d) lineLaw f ≤ 1 / 100 →
    ∃ g : (Fin m → F) → F,
      bestLoss (code F m d) (EndToEnd.code_nonempty d) lineLaw g ≤
        bestLoss (code F m d) (EndToEnd.code_nonempty d) lineLaw f / 2 ∧
      wordDist univ f g ≤ 2 * bestLoss (code F m d) (EndToEnd.code_nonempty d) lineLaw f

/-- Friedl–Sudan descent with the exact decoding factor four. The only remaining input is the
one-step contraction estimate for the best local-answer table. -/
theorem friedlSudan_of_halving (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (step : HalvingStep F m d) : FriedlSudan C lineLaw := by
  classical
  let L (f : W) : ℝ := bestLoss C hC lineLaw f
  let D (f g : W) : ℝ := wordDist univ f g
  have hμ := lineLaw_isPairLaw (F := F) hm
  have hnonneg (f : W) : 0 ≤ L f := by
    unfold L bestLoss loss
    exact sum_nonneg fun b _ => mul_nonneg (hμ.nonneg b) (by positivity)
  have hdiag (f : W) : D f f = 0 := by simp [D, wordDist, mismatch]
  have htri (f g h : W) : D f h ≤ D f g + D g h := wordDist_triangle univ f g h
  intro g hg f hf
  have hmin : L f ≤ loss lineLaw g f := bestLoss_le hC hμ g hg f
  obtain ⟨P, hP0, hdist⟩ :=
    finite_halving L D hnonneg hdiag htri (1 / 100) step f (hmin.trans hf.le)
  have hLegal : ∀ S, lineLaw S ≠ 0 → Legal C S (best C hC P S) :=
    fun S _ => (best_table C hC P).choose_spec.1 S
  have hP : P ∈ C := mem_code_of_zero_line_loss hm hq (best C hC P) hLegal P hP0
  refine ⟨P, hP, ?_⟩
  have he : D f P =
      ((univ.filter fun x => P x ≠ f x).card : ℝ) / Fintype.card (Fin m → F) := by
    unfold D wordDist mismatch
    have h' (x : Fin m → F) : (if f x = P x then (0 : ℝ) else 1) =
        if P x ≠ f x then 1 else 0 := by by_cases h : f x = P x <;> simp [eq_comm, h]
    simp only [card_univ, h', mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
    ring
  rw [← he]
  exact hdist.trans (mul_le_mul_of_nonneg_left hmin (by norm_num))

/-- The source's classical constant on affine lines from the geometric halving step. -/
theorem classical_of_halving (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (step : HalvingStep F m d) : EndToEnd.Classical C lineLaw 100 :=
  classical_of_friedl_sudan hC (lineLaw_isPairLaw hm).nonneg
    (friedlSudan_of_halving hm hq step)

open Cslib.PCP Cslib.Quantum Matrix
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Pure quantum affine-line soundness with the source's absolute constant, reduced to the
geometric halving assertion. -/
theorem pure_soundness_of_halving (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (step : HalvingStep F m d)
    (G : TwoProverGame (Finset (Fin m → F)) (Fin m → F) W F)
    (hG : IsBlockGame lineLaw G)
    (St : QuantumStrategy (Finset (Fin m → F)) (Fin m → F) W F ι κ)
    (hSt : LegalStrategy C lineLaw St) :
    EndToEnd.ThreeBounds C lineLaw St (blockConstant 100) (1 - G.quantumWinProb St) :=
  EndToEnd.line_soundness_FS F m d hm hq (friedlSudan_of_halving hm hq step) G hG ι κ St hSt

/-- Mixed quantum affine-line soundness on the original spaces at the same absolute constant,
reduced to the geometric halving assertion. -/
theorem mixed_soundness_of_halving (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (step : HalvingStep F m d)
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (Alice : Finset (Fin m → F) → POVM W ι) (Bob : (Fin m → F) → POVM F κ)
    (hLegal : ∀ b, lineLaw b ≠ 0 → ∀ g, ¬Legal C b g → (Alice b).effect g = 0) :
    MixedBlock.ThreeBounds ρ C lineLaw Alice Bob (blockConstant 100)
      (MixedBlock.loss ρ lineLaw Alice Bob) :=
  MixedBlock.soundness hρ hρ1
    (MixedBlock.hyp_of_blockHyp (lineHyp hm hq (by norm_num : (1 : ℝ) ≤ 100)
      (classical_of_halving hm hq step))) Alice Bob hLegal

end Papers.LowTotalDegree.FriedlSudanProof
