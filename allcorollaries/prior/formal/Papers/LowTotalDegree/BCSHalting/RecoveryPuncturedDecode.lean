module

public import Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedDesign
public import Papers.LowTotalDegree.BCSHalting.SharpBlock

/-! Apply the verified sharp block theorem on the original mixed state. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedDesign

open RecoveryTripleDesign Cslib.Quantum
open scoped ComplexOrder

variable {F I n m : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] [Fintype I]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

open Classical in
/-- The classical punctured-code assertion discharges the block theorem's
entire combinatorial hypothesis, including normalization and separation. -/
theorem punctured_block_decode (hn : 2 < Fintype.card (I → F))
    {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (A : Finset (Point I F) → POVM (Point I F → ZMod 2) n) (B : Point I F → POVM (ZMod 2) m)
    (hlegal : ∀ S, design.mass S ≠ 0 → ∀ f, ¬ even S f → (A S).effect f = 0) :
    MixedBlock.ThreeBounds ρ traceCode design.mass A B (sharpBlockConstant 3)
      (MixedBlock.loss ρ design.mass A B) :=
  sharp_block hρ hρ1 (classical_hyp hn) A B hlegal

end Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedDesign
