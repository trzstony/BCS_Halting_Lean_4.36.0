module

public import Papers.LowTotalDegree.MixedBlockEvents
import Mathlib.Tactic

/-! The finite code uses two definitionally different enumerations of the
same alphabet. Their equality transports a POVM without any change to its
effects, the state, or event probabilities. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortPOVMTransport

open Matrix Finset Cslib.Quantum
open scoped BigOperators

variable {A B ι κ : Type} {f g : Fintype A} {p q : Fintype B}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def repack (P : @POVM A ι f _ _) : @POVM A ι g _ _ :=
  (Subsingleton.elim f g) ▸ P

theorem repack_effect (P : @POVM A ι f _ _) (a : A) :
    @POVM.effect A ι g _ _ (repack (g := g) P) a = @POVM.effect A ι f _ _ P a := by
  cases Subsingleton.elim f g
  rfl

theorem repack_proj (P : @POVM A ι f _ _) (h : @EndToEnd.IsProjPOVM A ι f _ _ P) :
    @EndToEnd.IsProjPOVM A ι g _ _ (repack P) := by
  cases Subsingleton.elim f g
  exact h

theorem prob_repack (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (P : @POVM A ι f _ _) (Q : @POVM B κ p _ _) (bad : A → B → Prop) :
    @MixedBlock.prob ι κ A B _ _ _ _ g q ρ (repack P) (repack Q) bad =
      @MixedBlock.prob ι κ A B _ _ _ _ f p ρ P Q bad := by
  cases Subsingleton.elim f g
  cases Subsingleton.elim p q
  rfl

theorem prob_repack_left (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (P : @POVM A ι f _ _) (Q : @POVM B κ p _ _) (bad : A → B → Prop) :
    @MixedBlock.prob ι κ A B _ _ _ _ g p ρ (repack P) Q bad =
      @MixedBlock.prob ι κ A B _ _ _ _ f p ρ P Q bad := by
  cases Subsingleton.elim f g
  rfl

theorem expect_inst (f g : Fintype A) (v : A → ℝ) :
    (𝔼 a ∈ @univ A f, v a) = 𝔼 a ∈ @univ A g, v a := by
  cases Subsingleton.elim f g
  rfl

end Papers.LowTotalDegree.ProjectionPCPShortPOVMTransport
