module

public import Papers.LowTotalDegree.ExtendedBlockPreparation
public import Papers.LowTotalDegree.BlockFinalization
import Mathlib.Tactic

/-! Compression of the complete word predictor preserves its evaluation error. -/

@[expose] public section

namespace Papers.LowTotalDegree.ExtendedBlock

open Matrix Finset Cslib.PCP Cslib.Quantum StrategyMatrix EndToEnd
open _root_.Papers.LowTotalDegree.Filter FilterIteration
open scoped ComplexOrder

variable {X Sig ι κ L : Type} [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype L]
  {allowed : Finset X → (X → Sig) → Prop} {μ : Finset X → ℝ} {δ : ℝ}
  {St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ}

omit [Fintype L] in
private lemma eval_complement {n : Type} [Fintype n] [DecidableEq n]
    (M : POVM (X → Sig) n) (x : X) (a : Sig) :
    1 - grp (fun (g : X → Sig) x => g x) M.effect x a =
      ∑ g ∈ univ.filter (fun g => g x ≠ a), M.effect g := by
  classical
  unfold grp
  rw [← M.sum_effect, ← Finset.sum_filter_add_sum_filter_not univ (fun g : X → Sig => g x = a)]
  abel

/-- No approximation is incurred by compressing the word predictor back to the input state. -/
theorem PreparedBlock.predictor_loss (P : PreparedBlock allowed μ St δ) (ev : L → X → Sig)
    (F : POVM L (AnalysisIndex X Sig ι κ)) :
    eX (queryWeight μ) Prod.snd (fun j => grp (fun (g : X → Sig) x => g x)
      (P.alice j.1).effect j.2) ev P.V F.effect =
    ∑ j : Finset X × X, queryWeight μ j *
      pr St.state (St.alice j.1) (transposePOVM (compressPOVM P.right P.right_iso F))
        (fun g w => g j.2 ≠ ev w j.2) := by
  classical
  unfold eX
  refine sum_congr rfl fun j _ => congrArg (fun x => queryWeight μ j * x) ?_
  simp only [eval_complement, Matrix.sum_mul, trace_sum, Complex.re_sum]
  rw [← P.alice_compress j.1, ← pr_isometric St.state P.left P.right P.left_iso P.right_iso
      (P.alice j.1) F,
    ← P.coeff_eq]
  unfold pr
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [Finset.sum_filter]
  refine sum_congr rfl fun g _ => ?_
  split_ifs
  · rw [prob_trace, coeff_hs]
    change ((P.alice j.1).effect g * P.V * F.effect w * P.V).trace.re =
      (P.Vᴴ * ((P.alice j.1).effect g * P.V * (F.effect w)ᵀᵀ)).trace.re
    rw [P.pos.isHermitian.eq, Matrix.transpose_transpose, Matrix.trace_mul_comm]
  · rfl

end Papers.LowTotalDegree.ExtendedBlock
