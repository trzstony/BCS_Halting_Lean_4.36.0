module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Tactic

/-! The completion extension is multiplicative on linear isometries. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HilbertCompletionAction

open UniformSpace

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

def completionHom : (H →ₗᵢ[ℂ] H) →* (Completion H →ₗᵢ[ℂ] Completion H) where
  toFun f := f.completion
  map_one' := by
    apply LinearIsometry.ext
    intro z
    refine Completion.induction_on z
      (isClosed_eq (LinearIsometry.continuous _) (LinearIsometry.continuous _)) ?_
    intro a
    rw [LinearIsometry.completion_apply_coe]
    rfl
  map_mul' f g := by
    change (f * g).completion = f.completion * g.completion
    apply LinearIsometry.ext
    intro z
    refine Completion.induction_on z
      (isClosed_eq (LinearIsometry.continuous _) (LinearIsometry.continuous _)) ?_
    intro a
    change (f * g).completion (a : Completion H) =
      f.completion (g.completion (a : Completion H))
    rw [LinearIsometry.completion_apply_coe, LinearIsometry.completion_apply_coe,
      LinearIsometry.completion_apply_coe]
    rfl


end Papers.LowTotalDegree.BCSHalting.HilbertCompletionAction
