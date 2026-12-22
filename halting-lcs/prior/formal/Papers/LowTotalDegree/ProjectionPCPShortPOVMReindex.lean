module

public import Papers.LowTotalDegree.ProjectionPCPShortPOVMTransport
import Mathlib.Tactic

/-! Rebuild a POVM over a different enumeration with definitionally unchanged
effects. Only the proof of its sum-to-one property is transported. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortPOVMReindex

open Matrix Finset Cslib.Quantum
open scoped BigOperators

variable {A B ι κ : Type} {f g : Fintype A} {p q : Fintype B}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def rebuild (P : @POVM A ι f _ _) : @POVM A ι g _ _ where
  effect := @POVM.effect A ι f _ _ P
  posSemidef := @POVM.posSemidef A ι f _ _ P
  sum_effect := by
    rw [show @univ A g = @univ A f from congrArg (fun e => @univ A e) (Subsingleton.elim g f)]
    exact @POVM.sum_effect A ι f _ _ P

theorem rebuild_effect (P : @POVM A ι f _ _) (a : A) :
    @POVM.effect A ι g _ _ (rebuild (g := g) P) a = @POVM.effect A ι f _ _ P a := rfl

theorem rebuild_proj (P : @POVM A ι f _ _) (h : @EndToEnd.IsProjPOVM A ι f _ _ P) :
    @EndToEnd.IsProjPOVM A ι g _ _ (rebuild P) := h

theorem prob_rebuild (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (P : @POVM A ι f _ _) (Q : @POVM B κ p _ _) (bad : A → B → Prop) :
    @MixedBlock.prob ι κ A B _ _ _ _ g q ρ (rebuild P) (rebuild Q) bad =
      @MixedBlock.prob ι κ A B _ _ _ _ f p ρ P Q bad := by
  cases Subsingleton.elim f g
  cases Subsingleton.elim p q
  rfl

theorem prob_rebuild_left (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (P : @POVM A ι f _ _) (Q : @POVM B κ p _ _) (bad : A → B → Prop) :
    @MixedBlock.prob ι κ A B _ _ _ _ g p ρ (rebuild P) Q bad =
      @MixedBlock.prob ι κ A B _ _ _ _ f p ρ P Q bad := by
  cases Subsingleton.elim f g
  rfl

end Papers.LowTotalDegree.ProjectionPCPShortPOVMReindex
