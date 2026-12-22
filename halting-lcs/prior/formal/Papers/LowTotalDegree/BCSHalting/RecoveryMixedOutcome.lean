module

public import Papers.LowTotalDegree.BCSHalting.RecoveryBLRAnswer

/-! Outcome relabeling holds for the unchanged density operator. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryBLRAnswer

open Cslib.Quantum StrategyMatrix Finset
open scoped ComplexOrder

variable {n m A B L R : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  [Fintype A] [Fintype B] [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

theorem mixed_prob_mapOutcome {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef)
    (M : POVM A n) (N : POVM B m) (f : A → L) (g : B → R) (bad : L → R → Prop) :
    MixedBlock.prob ρ (mapOutcome f M) (mapOutcome g N) bad =
      MixedBlock.prob ρ M N (fun a b => bad (f a) (g b)) := by
  simp only [MixedBlock.prob, ← MixedDensity.column_event hρ]
  exact sum_congr rfl (fun i _ => pr_mapOutcome _ f g M N bad)

end Papers.LowTotalDegree.BCSHalting.RecoveryBLRAnswer
