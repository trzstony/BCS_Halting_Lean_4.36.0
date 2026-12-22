module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseAveraging
public import Papers.LowTotalDegree.BCSHalting.CVYBaseLabels
import Mathlib.Tactic

/-! Each original checked comparison, with all of its independent
uniform masks, has exactly twice its rejection probability as defect. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset Cslib.Quantum StrategyMatrix CVYFullWordWalk
open MixedBlock (prob)
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Frobenius

variable {D : Type} [Fintype D] [DecidableEq D]
variable {I J W : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype W] [DecidableEq W]
variable {k : ℕ}

local notation "Mat" => Matrix D D ℂ

/-- The exact pullback from distinct vector generators to question/mask names. -/
def questionUnitary (U : Binary k → unitary Mat) (f : Binary k →ₗ[Bit] Bits I) :
    Bits I → unitary Mat := fun t => U (pulledMask f t)

omit [DecidableEq I] in
theorem questionUnitary_zero (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (f : Binary k →ₗ[Bit] Bits I) : questionUnitary U f 0 = 1 := by
  rw [questionUnitary, pulledMask_zero, h0]

theorem actualParityWord_eval (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (f : Binary k →ₗ[Bit] Bits I) (g : Binary k →ₗ[Bit] Bits J)
    (L : Bits I →ₗ[Bit] Bits W) (R : Bits J →ₗ[Bit] Bits W)
    (w : Bits W) (t : Bits I) (u : Bits J) :
    eval U (actualParityWord k f g L R w t u) =
      (shiftUnitary (questionUnitary U f) t (pulledMask L w))⁻¹ *
        shiftUnitary (questionUnitary U g) u (pulledMask R w) := by
  simp only [actualParityWord, parityWord, eval_append, vectorLetter_sound _ h0,
    ite_true, shiftUnitary, questionUnitary,
    _root_.mul_inv_rev, inv_inv, mul_assoc, Bool.false_eq_true, ite_false]

/-- Average a physical disagreement event over all uniform comparison
coordinates, while keeping the effects, state and question pair fixed. -/
private theorem uniformMask_loss [Nonempty D] (P : POVM (Bits I) D) (Q : POVM (Bits J) D)
    (L : Bits I →ₗ[Bit] Bits W) (R : Bits J →ₗ[Bit] Bits W) :
    (𝔼 w : Bits W, prob (maxDensity D) P Q (fun a b =>
      a ⬝ᵥ pulledMask L w ≠ b ⬝ᵥ pulledMask R w)) =
      prob (maxDensity D) P Q (fun a b => L a ≠ R b) / 2 := by
  classical
  have h (a : Bits I) (b : Bits J) (r : ℝ) :
      (𝔼 w : Bits W, (if L a ⬝ᵥ w ≠ R b ⬝ᵥ w then r else 0)) =
        (if L a ≠ R b then r else 0) / 2 := by
    have he (w : Bits W) :
        (if L a ⬝ᵥ w ≠ R b ⬝ᵥ w then r else 0) =
          (if L a ⬝ᵥ w ≠ R b ⬝ᵥ w then (1 : ℝ) else 0) * r := by
      split <;> simp
    simp_rw [he]
    rw [← expect_mul univ, uniformMask_separates]
    split <;> ring
  unfold prob
  simp_rw [pulledMask_pair, expect_sum_comm, h, sum_div]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hb : L a ≠ R b
  · simp only [ite_eq_left hb]
  · simp only [ite_eq_right hb]

/-- The exact normalized squared defect averaged over the manuscript's
independent mask draws is twice the actual unmasked comparator loss. -/
theorem actualComparison_defect_exact [Nonempty D] (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (f : Binary k →ₗ[Bit] Bits I) (g : Binary k →ₗ[Bit] Bits J)
    (L : Bits I →ₗ[Bit] Bits W) (R : Bits J →ₗ[Bit] Bits W) :
    (𝔼 w : Bits W, 𝔼 t : Bits I, 𝔼 u : Bits J,
      hsSq ((eval U (actualParityWord k f g L R w t u)).val - 1)) =
      2 * prob (maxDensity D)
        (transposePOVM (fourierPOVM (questionUnitary U f)))
        (fourierPOVM (questionUnitary U g)) (fun a b => L a ≠ R b) := by
  simp_rw [actualParityWord_eval _ h0, parityRelator_average_exact]
  simp only [← smul_eq_mul (4 : ℝ), ← smul_expect, uniformMask_loss]
  ring

end Papers.LowTotalDegree.BCSHalting.CVYBase
