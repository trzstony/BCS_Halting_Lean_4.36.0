module

public import Papers.LowTotalDegree.GridFinalization
public import Papers.LowTotalDegree.MixedDensity
public import Papers.LowTotalDegree.StrategyDistance
import Mathlib.Tactic

/-! Exact Born interpretation of the grid's finite mixed coefficient family. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset StrategyMatrix MixedDensity MixedRounding Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder

variable {N H A : Type} [Fintype N] [DecidableEq N] [Fintype H] [DecidableEq H] [Fintype A]

omit [Fintype A] in
theorem grid_density_unit {ρ : Matrix (N × H) (N × H) ℂ} (hρ : ρ.PosSemidef)
    (hρ₁ : ρ.trace = 1) : (rightDensity (column hρ)).trace = 1 := by
  rw [rightDensity, trace_sum, column_trace hρ, hρ₁]

open scoped Classical in
theorem grid_density_loss {ρ : Matrix (N × H) (N × H) ℂ} (hρ : ρ.PosSemidef)
    (P : POVM A N) (Q : POVM A H) :
    lossSum (column hρ) P.effect (transposePOVM Q).effect =
      ∑ a, ∑ b, if a ≠ b then ((P.effect a ⊗ₖ Q.effect b) * ρ).trace.re else 0 := by
  calc
    _ = ∑ j, EndToEnd.pr (Dilation.hs (column hρ j)) P Q (fun a b => a ≠ b) := by
      exact sum_congr rfl fun j _ => by
        change rectLoss (column hρ j) P.effect (transposePOVM Q).effect = _
        simpa only [coeff_hs] using rectLoss_eq_pr (Dilation.hs (column hρ j)) P Q
    _ = _ := by
      rw [column_event hρ P Q (fun a b => a ≠ b)]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases hab : a ≠ b <;> simp [hab]

end Papers.LowTotalDegree.Grid
