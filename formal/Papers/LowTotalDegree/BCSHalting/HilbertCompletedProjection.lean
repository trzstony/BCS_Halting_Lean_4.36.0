module

public import Papers.LowTotalDegree.BCSHalting.HilbertCompletionAction
public import Papers.LowTotalDegree.BCSHalting.HilbertFixedProjection

/-! Fixed projection on the completion of a pre-Hilbert action, with
transport of dense labels and invariant-vector pairings. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HilbertCompletedProjection

open UniformSpace HilbertCompletionAction
open scoped InnerProductSpace

variable {G H : Type} [Monoid G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : G →* (H →ₗᵢ[ℂ] H))

abbrev action : G →* (Completion H →ₗᵢ[ℂ] Completion H) := completionHom.comp U

theorem action_coe (g : G) (x : H) :
    action U g (x : Completion H) = ((U g) x : Completion H) :=
  (U g).completion_apply_coe x

def project : Completion H →L[ℂ] Completion H :=
  HilbertFixedProjection.expectation (fun g => action U g)

theorem coe_fixed (x : H) (hx : ∀ g, U g x = x) (g : G) :
    action U g (x : Completion H) = (x : Completion H) := by
  rw [action_coe, hx]

theorem project_inner (x : H) (hx : ∀ g, U g x = x) (v : Completion H) :
    ⟪(x : Completion H), project U v⟫_ℂ = ⟪(x : Completion H), v⟫_ℂ :=
  HilbertFixedProjection.expectation_inner (fun g => action U g) v _ (coe_fixed U x hx)

end Papers.LowTotalDegree.BCSHalting.HilbertCompletedProjection
