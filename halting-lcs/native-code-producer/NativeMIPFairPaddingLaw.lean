import NativeMIPFairPadding

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeMIPFairPadding
open QuantumParallelRepetition
open scoped BigOperators
noncomputable section

variable {I X Y A B X' Y' : Type}
variable [Fintype I] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype X'] [Fintype Y'] [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y']
variable (G : Game X Y A B) (ex : X ↪ X') (ey : Y ↪ Y')
variable (r : I → X × Y)

theorem weight_count
    (hm : ∀ x y, G.questionWeight x y =
      (∑ i, if r i = (x,y) then (1 : ℝ) else 0) / Fintype.card I)
    (x : X') (y : Y') :
    weight G ex ey x y =
      (∑ i, if (ex (r i).1,ey (r i).2) = (x,y) then (1 : ℝ) else 0) / Fintype.card I := by
  classical
  by_cases hx : x ∈ Set.range ex
  · by_cases hy : y ∈ Set.range ey
    · obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      rw [weight_image,hm]
      simp only [Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      cases r i; simp [Prod.mk.injEq]
    · rw [weight_outside G ex ey x y (Or.inr hy)]
      have hz (i : I) : (ex (r i).1,ey (r i).2) ≠ (x,y) :=
        fun h => hy ⟨(r i).2,congrArg Prod.snd h⟩
      simp [hz]
  · rw [weight_outside G ex ey x y (Or.inl hx)]
    have hz (i : I) : (ex (r i).1,ey (r i).2) ≠ (x,y) :=
      fun h => hx ⟨(r i).1,congrArg Prod.fst h⟩
    simp [hz]

end
end HaltingLCS.NativeMIPFairPadding

#print axioms HaltingLCS.NativeMIPFairPadding.weight_count
