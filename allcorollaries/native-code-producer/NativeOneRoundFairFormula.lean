import NativeOneRoundFairExpand
import NativeMIPFairGame

set_option autoImplicit false
set_option maxHeartbeats 145000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeMIPFairGame
open Matrix MIPRE
open scoped BigOperators Kronecker
noncomputable section

private theorem single_pair_value {X Y A B : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y]
    (μ : X → Y → ℝ) (D : X → Y → A → B → Bool) (E : X → Y → A → B → ℝ)
    (x : X) (y : Y) (P : A → B → Bool)
    (hμ : ∀ u v, μ u v = if u = x ∧ v = y then 1 else 0)
    (hD : ∀ a b, D x y a b = P a b) :
    (∑ u, ∑ v, ∑ a, ∑ b, μ u v * (if D u v a b then 1 else 0) * E u v a b) =
      ∑ a, ∑ b, if P a b then E x y a b else 0 := by
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [hμ,hD]
      cases P a b <;> simp
    · intro v _ hv
      simp [hμ,hv]
    · simp
  · intro u _ hu
    simp [hμ,hu]
  · simp

theorem branch_score (d : FairData) (t : Branch) (S₀ : S d)
    (x y : Fin (nX d+1)) (P : Fin (nA d+1) → Fin (nA d+1) → Bool)
    (hm : ∀ u v, (branchGameData d t).game.μ u v = if u = x ∧ v = y then 1 else 0)
    (hp : ∀ a b, (branchGameData d t).game.D x y a b = P a b) :
    (onGame d t S₀).value =
      ∑ a, ∑ b, if P a b then
        (star S₀.ψ ⬝ᵥ ((S₀.PA.M x a ⊗ₖ S₀.PB.M y b) *ᵥ S₀.ψ)).re else 0 :=
  (onGame_value_formula d t S₀).trans
    (single_pair_value _ _ _ x y P hm hp)


end
end HaltingLCS.NativeMIPFairGame
