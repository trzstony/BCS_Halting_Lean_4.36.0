import NativeMIPFairGame
import NativeMIPFairMerge

set_option autoImplicit false
set_option maxHeartbeats 16000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeMIPFairGame
open Matrix MIPRE
open scoped BigOperators Kronecker
noncomputable section

private theorem generic_value_formula {X Y A B : Type} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G H : Game X Y A B) (S₀ : TensorProductStrategy G) :
    (NativeMIPFairMerge.onGame (H := H) S₀).value =
      ∑ u, ∑ v, ∑ a, ∑ c,
        H.μ u v * (if H.D u v a c then 1 else 0) *
        (star S₀.ψ ⬝ᵥ ((S₀.PA.M u a ⊗ₖ S₀.PB.M v c) *ᵥ S₀.ψ)).re := rfl

/-- Value expansion before specialization to a numeric verifier. -/
theorem onGame_value_formula (d : FairData) (b : Branch) (S₀ : S d) :
    (onGame d b S₀).value =
      ∑ u, ∑ v, ∑ a, ∑ c,
        (branchGameData d b).game.μ u v * (if (branchGameData d b).game.D u v a c then 1 else 0) *
        (star S₀.ψ ⬝ᵥ ((S₀.PA.M u a ⊗ₖ S₀.PB.M v c) *ᵥ S₀.ψ)).re :=
  generic_value_formula (base d).game (branchGameData d b).game S₀


end
end HaltingLCS.NativeMIPFairGame
