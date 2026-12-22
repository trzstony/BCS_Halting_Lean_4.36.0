module

public import Papers.LowTotalDegree.RevisedTensor.WordTrace
public import Papers.LowTotalDegree.StrategyOutcomes
public import Papers.LowTotalDegree.FilterIteration
import Mathlib.Tactic

/-! Born probabilities in the original rectangle coordinates. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset Cslib.PCP Cslib.Quantum StrategyMatrix FilterIteration EndToEnd

variable {X A G I N H : Type} [Fintype X] [DecidableEq X]
  [Fintype G] [Fintype I] [Fintype N] [Fintype H]

open scoped Classical in
theorem blockError_pr [DecidableEq N] [DecidableEq H] {μ : Finset X → ℝ} (hl : IsPairLaw μ)
    (tag : Finset X → G → X → A) (B : Finset X → POVM G N)
    (Z : Matrix N H ℂ) (K : X → POVM I H) (a : X → I → A) :
    blockError (fromDistinctPairs hl) (fun s x g => tag s g x) (fun s => (B s).effect) Z
        (fun x => (transposePOVM (K x)).effect) a =
      ∑ j : Finset X × X, queryWeight μ j *
        pr (Dilation.hs Z) (B j.1) (K j.2) (fun g i => tag j.1 g j.2 ≠ a j.2 i) := by
  rw [Fintype.sum_prod_type]
  unfold blockError
  refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
  change queryWeight μ (s, x) * _ = queryWeight μ (s, x) * _
  congr 1
  rw [pr_trace, coeff_hs, Finset.sum_comm]
  refine sum_congr rfl fun g _ => sum_congr rfl fun i _ => ?_
  simp only [transposePOVM, Matrix.mul_assoc]

end Papers.LowTotalDegree.RevisedTensor
