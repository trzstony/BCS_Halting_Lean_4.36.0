module

public import Papers.LowTotalDegree.BCSHalting.CVYBitSoundness
public import Papers.LowTotalDegree.BCSHalting.CVYBitPerfect
import Mathlib.Tactic

/-! Instantiate the generic same-state CVY bit decoder on the field,
geometry, and exact sampler of the checked perfect-strategy construction. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Matrix Cslib.Quantum
open MixedBlock (prob)
open scoped BigOperators ComplexOrder

theorem bitInnerDim_le_outerDegree (k : ℕ) : bitInnerDim k ≤ bitOuterTestDegree k := by
  change bitInnerDim k ≤ bitInnerDim k * 2 ^ (bitInnerDim k - 1)
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "F₀" => BitField 3200 k
local notation "M₀" => bitOuterDim k
local notation "S₀" => bitInnerDim k

/-- Concrete statement: every finite-dimensional strategy has a single
projective bit-string decoder on Alice's original space, with linear
error against Bob's original indexed answers, on the same density. -/
theorem concreteBitSoundness {ρ : Density} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hk : 0 < k) (A : AliceQuestion F₀ k M₀ S₀ → POVM (Coefficients F₀ S₀) ι)
    (B : BobFieldQuestion F₀ k M₀ S₀ → POVM F₀ κ) (Bob : Fin k → POVM Bit κ) :
    ∃ M : POVM (Fin k → Bit) ι, EndToEnd.IsProjPOVM M ∧
      (𝔼 i : Fin k, prob ρ M (Bob i) (fun a y => a i ≠ y)) ≤
        (21 + 39 * RevisedTensor.revisedConstant 100) *
          cvyProbeConstant (RevisedTensor.revisedConstant 100) *
          bitRealExpect (concreteBitTestLaw 3200 k hk)
            (cvyQuantumLoss ρ (concreteBitFunctional 3200 k) A B Bob) := by
  have hqb := (bitField_bounds 3200 k).2.2
  have hqs : 3200 * (S₀ + 1) ≤ Fintype.card F₀ :=
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (bitInnerDim_le_outerDegree k))).trans hqb
  exact cvyBitSoundness hρ htr hk (bitOuterDim_pos k) (bitInnerDim_pos k) (by rfl)
    hqs hqb (gridPoint (concreteGridNodes 3200 k) ∘ concreteGridLabels k)
      (concreteBitFunctional 3200 k) A B Bob

end Papers.LowTotalDegree.BCSHalting.CVY
