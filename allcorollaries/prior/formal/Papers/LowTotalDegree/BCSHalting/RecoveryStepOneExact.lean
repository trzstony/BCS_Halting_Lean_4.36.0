module

public import Papers.LowTotalDegree.BCSHalting.RecoveryStepOneGeometry
public import Papers.LowTotalDegree.BCSHalting.RecoveryLineAdapter

/-! The exact quantitative Step 1 conditioning theorem on the original
density and actual point-bit operators, including the factor (q+1)/q. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryStepOneExact

open Matrix Cslib.Quantum LocalVerifierSampler
open RecoveryComparison RecoveryReadout RecoveryLineAdapter RecoveryLineConditioning
open RecoveryStepOneGeometry
open scoped BigOperators ComplexOrder MatrixOrder

variable {F ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "Point" => Fin n → F
local notation "NZ" => ThreeVariableVerifierCore.TraceIndex F

/-- Restricting a decoded line measurement to point entries costs
(q+1)/q exactly as a worst-case change of sampling law. Bob's point-bit
measurement is the one of the original input strategy. -/
theorem conditioned_prediction {ρ : Density} (hρ : ρ.PosSemidef) (hn : 0 < n)
    (A : Line F n → POVM (F × F) ι)
    (M : Point → NZ → POVM Bool κ)
    (B : Line F n → Index F → POVM Bool κ)
    (hB : ∀ l r z, B l (pointIndex r z) = M (point l z) r)
    (l : Line F n) :
    (𝔼 r : NZ, 𝔼 z : F, disagree ρ (affineLinePOVM hn A l.val) (M (point l z) r)
      (fun w => traceBit r.val (w (point l z))) id) ≤
      (((Fintype.card F : ℝ) + 1) / (Fintype.card F : ℝ)) * puncturedLoss ρ (A l) (B l) := by
  simp only [pointLoss_eq hρ hn A M B hB]
  exact condition_nonzero_exact
    (fun i => disagree ρ (A l) (B l i) (fun a => traceBit 1 (i.val.1 * a.1 + i.val.2 * a.2)) id)
    (fun _ => disagree_nonneg hρ _ _ _ _)

end Papers.LowTotalDegree.BCSHalting.RecoveryStepOneExact
