module

public import Papers.LowTotalDegree.ProjectionPCPShortDetection
public import Papers.LowTotalDegree.ProjectionPCPShortConstraintTransfer
import Mathlib.Tactic

/-! Transfer designated equality checks to recovered vector answers. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortParityTransfer

open Matrix Finset Cslib.Quantum StrategyMatrix
open ProjectionPCPShortTables ProjectionPCPShortDetection
open BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open scoped BigOperators ComplexOrder Kronecker

variable {J ι κ A B R : Type} [Fintype J] [DecidableEq J]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Fintype A] [Fintype B] [Fintype R]

theorem designated_chain {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    (P : POVM A ι) (Q : POVM A κ) (T : POVM R ι) (U : POVM B κ)
    (readL : A → Bit) (readT : R → Bit) (readR : B → Bit) :
    MixedBlock.prob ρ P U (fun a b => readL a ≠ readR b) ≤ 3 *
      (MixedBlock.prob ρ P Q (· ≠ ·) +
      MixedBlock.prob ρ T Q (fun t q => readT t ≠ readL q) +
      MixedBlock.prob ρ T U (fun t b => readT t ≠ readR b)) := by
  have h := chain3 hρ (mapOutcome readL P) (mapOutcome readT T)
    (mapOutcome readL Q) (mapOutcome readR U)
  simp only [prob_map hρ] at h
  have h' : MixedBlock.prob ρ P Q (fun a b => readL a ≠ readL b) ≤ MixedBlock.prob ρ P Q (· ≠ ·) :=
    prob_mono hρ P Q (fun _ _ hn e => hn (congrArg readL e))
  linarith only [h, h']

theorem vector_detection {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    (P : POVM A ι) (Q : POVM B κ) (v : A → J → Bit) (w : B → J → Bit) :
    MixedBlock.prob ρ P Q (fun a b => v a ≠ w b) ≤ 2 *
      (𝔼 r : Point J Bit, MixedBlock.prob ρ P Q (fun a b => v a ⬝ᵥ r.val ≠ w b ⬝ᵥ r.val)) := by
  classical
  unfold MixedBlock.prob
  simp only [Finset.expect_sum_comm, mul_sum]
  refine sum_le_sum (fun a _ => sum_le_sum (fun b _ => ?_))
  let mass := ((P.effect a ⊗ₖ Q.effect b) * ρ).trace.re
  have hm : 0 ≤ mass := pair_mass_nonneg hρ P Q a b
  have hav (r : Point J Bit) :
      @ite ℝ (v a ⬝ᵥ r.val ≠ w b ⬝ᵥ r.val) (Classical.propDecidable _) mass 0 =
      (if v a ⬝ᵥ r.val ≠ w b ⬝ᵥ r.val then (1 : ℝ) else 0) * mass := by
    split_ifs <;> simp
  change @ite ℝ (v a ≠ w b) (Classical.propDecidable _) mass 0 ≤ 2 * (𝔼 r : Point J Bit,
    @ite ℝ (v a ⬝ᵥ r.val ≠ w b ⬝ᵥ r.val) (Classical.propDecidable _) mass 0)
  simp_rw [hav]
  rw [← expect_mul]
  by_cases h : v a = w b
  · simp [h]
  · rw [ite_eq_left h]
    have hp := mul_le_mul_of_nonneg_right (punctured_detection (v a) (w b) h) hm
    linarith only [hp]

end Papers.LowTotalDegree.ProjectionPCPShortParityTransfer
