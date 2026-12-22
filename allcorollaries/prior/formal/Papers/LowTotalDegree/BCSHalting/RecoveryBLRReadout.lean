module

public import Papers.LowTotalDegree.BCSHalting.RecoveryBLRIndex
public import Papers.LowTotalDegree.BCSHalting.RecoveryBLRAnswer
public import Papers.LowTotalDegree.BCSHalting.RecoveryLineAdapter
import Mathlib.Tactic

/-! Read each recovered punctured trace-code word as its intercept and
slope. This leaves the original point prediction probability unchanged. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryBLRReadout

open Finset Matrix Cslib.Quantum StrategyMatrix
open RecoveryPuncturedDesign RecoveryLineAdapter RecoveryDistance
open RecoveryAffineDecoder (event_eq_of_left_support)
open RecoveryBLRAnswer (bit)
open MixedBlock (prob)
open scoped BigOperators ComplexOrder MatrixOrder

variable {F ι κ : Type}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "Pt" => RecoveryPuncturedDesign.Point (Fin 2) F
local notation "RawIndex" => LocalVerifierSampler.Index F

omit [DecidableEq F] in
theorem exists_word_coefficient {w : Pt → ZMod 2} (h : w ∈ traceCode) :
    ∃ a : Fin 2 → F, traceWord a = w := by
  classical
  simpa only [traceCode, mem_image, mem_univ, true_and] using h

open scoped Classical in
/-- Choose a trace-code coefficient before seeing the checked index. -/
noncomputable def coefficient (w : Pt → ZMod 2) : Fin 2 → F :=
  if h : w ∈ traceCode then (exists_word_coefficient h).choose else 0

theorem coefficient_spec {w : Pt → ZMod 2} (h : w ∈ traceCode) :
    traceWord (coefficient w) = w := by
  rw [coefficient, dite_eq_left h]
  exact (exists_word_coefficient h).choose_spec

noncomputable def readPair (w : Pt → ZMod 2) : F × F := (coefficient w 0, coefficient w 1)

omit [Fintype F] [DecidableEq F] in
private theorem compare_bit_of_trace (v : F) (b : Bool) :
    RecoveryReadout.traceBit 1 v ≠ b ↔ Algebra.trace (ZMod 2) F v ≠ bit b := by
  have h (a : ZMod 2) : a = 0 ∨ a = 1 := by
    fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases h (Algebra.trace (ZMod 2) F v) with hv | hv <;> cases b <;>
    simp [RecoveryReadout.traceBit, bit, hv]

variable [Fintype (RecoveryPuncturedDesign.Point (Fin 2) F → ZMod 2)]

theorem prediction_of_readPair {ρ : Density} (hρ : ρ.PosSemidef)
    (A : POVM (Pt → ZMod 2) ι) (B : RawIndex → POVM Bool κ)
    (hA : ∀ w ∉ traceCode, A.effect w = 0) (x : Pt) :
    RecoveryComparison.disagree ρ (mapOutcome readPair A) (B (RecoveryBLRIndex.indexEquiv F x))
      (fun a => RecoveryReadout.traceBit 1
        ((RecoveryBLRIndex.indexEquiv F x).val.1 * a.1 +
          (RecoveryBLRIndex.indexEquiv F x).val.2 * a.2))
      id =
    prob ρ A (mapOutcome bit (B (RecoveryBLRIndex.indexEquiv F x))) (fun w b => w x ≠ b) := by
  rw [RecoveryComparison.disagree, ← mapOutcome_id (B (RecoveryBLRIndex.indexEquiv F x)),
    prob_map hρ, ← mapOutcome_id A, prob_map hρ]
  have hAA : mapOutcome id A = A := mapOutcome_id A
  simp only [hAA, mapOutcome_id, id_eq]
  apply event_eq_of_left_support A (B (RecoveryBLRIndex.indexEquiv F x)) traceCode hA
  intro w hw b
  rw [compare_bit_of_trace]
  have he := congrFun (coefficient_spec hw) x
  rw [RecoveryBLRIndex.traceWord_eq F] at he
  simpa only [readPair] using (show
    (Algebra.trace (ZMod 2) F
      ((RecoveryBLRIndex.indexEquiv F x).val.1 * coefficient w 0 +
        (RecoveryBLRIndex.indexEquiv F x).val.2 * coefficient w 1) ≠ bit b) ↔
        w x ≠ bit b by rw [he])

variable [Fintype (RecoveryPuncturedDesign.Point (Fin 2) F)]

/-- Pushing the supported trace-codeword outcomes to intercept/slope keeps
the exact prediction loss with the original non-enlarged density. -/
theorem puncturedLoss_readPair {ρ : Density} (hρ : ρ.PosSemidef)
    (A : POVM (Pt → ZMod 2) ι) (B : RawIndex → POVM Bool κ)
    (hA : ∀ w ∉ traceCode, A.effect w = 0) :
    puncturedLoss ρ (mapOutcome readPair A) B =
      (∑ x : Pt, prob ρ A (mapOutcome bit (B (RecoveryBLRIndex.indexEquiv F x)))
        (fun w b => w x ≠ b)) / Fintype.card Pt := by
  unfold puncturedLoss
  rw [show _ / (Fintype.card Pt : ℝ) =
      (𝔼 x : Pt, prob ρ A (mapOutcome bit (B (RecoveryBLRIndex.indexEquiv F x)))
        (fun w b => w x ≠ b)) from by
    rw [RecoveryMaskMarginals.expect_eq_inv_sum, div_eq_mul_inv, mul_comm]]
  symm
  exact Fintype.expect_equiv (RecoveryBLRIndex.indexEquiv F) _ _ fun x =>
    (prediction_of_readPair hρ A B hA x).symm

end Papers.LowTotalDegree.BCSHalting.RecoveryBLRReadout
