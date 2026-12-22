import MIPRE.Foundations.Games
import Mathlib.Tactic

/-! For seed-consistent acceptance, averaging over hidden seeds with one
strategy agrees with the corresponding merged question law. The measure
and support identities are separate from the strategy transport. -/
set_option autoImplicit false
namespace HaltingLCS.NativeMIPFairMerge

open MIPRE Matrix
open scoped BigOperators Kronecker
variable {X Y A B I : Type}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype I]

def onGame {G H : Game X Y A B} (S : TensorProductStrategy G) : TensorProductStrategy H :=
  ⟨S.dA,S.dB,S.ψ,S.ψ_unit,S.PA,S.PB⟩

theorem value_merge {G : Game X Y A B} (H : I → Game X Y A B)
    (mass : ∀ x y, G.μ x y = (∑ i, (H i).μ x y) / Fintype.card I)
    (same : ∀ i x y a b, 0 < (H i).μ x y → (H i).D x y a b = G.D x y a b)
    (S : TensorProductStrategy G) :
    S.value = (∑ i, (onGame (H := H i) S).value) / Fintype.card I := by
  classical
  have hTerm (i : I) (x : X) (y : Y) (a : A) (b : B) :
      (H i).μ x y * (if (H i).D x y a b then (1 : ℝ) else 0) =
      (H i).μ x y * (if G.D x y a b then (1 : ℝ) else 0) := by
    by_cases hp : 0 < (H i).μ x y
    · rw [same i x y a b hp]
    · rw [le_antisymm (le_of_not_gt hp) ((H i).μ_nonneg x y), zero_mul, zero_mul]
  simp only [TensorProductStrategy.value, onGame]
  simp_rw [hTerm, mass, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
  let f (i : I) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
    (H i).μ x y * (if G.D x y a b then 1 else 0) *
      (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)).re / Fintype.card I
  change (∑ x, ∑ y, ∑ a, ∑ b, ∑ i, f i x y a b) =
    ∑ i, ∑ x, ∑ y, ∑ a, ∑ b, f i x y a b
  calc
    _ = ∑ x, ∑ y, ∑ a, ∑ i, ∑ b, f i x y a b := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ i, ∑ a, ∑ b, f i x y a b := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ i, ∑ y, ∑ a, ∑ b, f i x y a b := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end HaltingLCS.NativeMIPFairMerge

#print axioms HaltingLCS.NativeMIPFairMerge.value_merge
