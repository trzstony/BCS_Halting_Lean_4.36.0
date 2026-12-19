module

public import Papers.LowTotalDegree.ProjectionPCPShortConstraintTransfer
public import Papers.LowTotalDegree.ProjectionPCPClauseEvents
import Mathlib.Tactic

/-! Transfer one clause's two tested equations through the common Bob
decoded measurement. The two raw Alice answers need not have a joint law. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortClauseTransfer

open Matrix Finset Cslib.Quantum
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open ProjectionPCPShortConstraintTransfer ProjectionPCPClauseEvents
open BCSHalting.RecoveryDistance
open scoped BigOperators ComplexOrder

variable {ι κ W Y : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Fintype W] [Fintype Y]

theorem local_clause_transfer {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    (A : POVM W ι) (D : POVM W κ) (B : POVM Y κ)
    (R₁ R₂ : POVM (Fin 4) ι) (k₁ k₂ : Kind)
    (bits₁ : W → Fin k₁.arity → Bit) (bits₂ : W → Fin k₂.arity → Bit)
    (bad : W → Prop)
    (hBad : ∀ w, D.effect w ≠ 0 → bad w → (¬ k₁.legal (bits₁ w)) ∨ (¬ k₂.legal (bits₂ w))) :
    MixedBlock.prob ρ A B (fun a _ => bad a) ≤
      MixedBlock.prob ρ A D (· ≠ ·) +
      (∑ i : Fin k₁.arity, MixedBlock.prob ρ R₁ D (fun t w => k₁.read t i ≠ bits₁ w i)) +
        (∑ i : Fin k₂.arity, MixedBlock.prob ρ R₂ D (fun t w => k₂.read t i ≠ bits₂ w i)) := by
  let bad₁ w := ¬ k₁.legal (bits₁ w)
  let bad₂ w := ¬ k₂.legal (bits₂ w)
  have h₁ := prob_union_le hρ A D (bad := fun a _ => bad a)
    (bad₁ := fun _ d => bad d) (bad₂ := (· ≠ ·)) fun a d h => by
      by_cases he : a = d
      · exact Or.inl (he ▸ h)
      · exact Or.inr he
  rw [prob_left_marginal ρ A D B bad, prob_right_marginal ρ A R₁ D bad] at h₁
  have h₂ := Tuple.prob_mono_supported hρ R₁ D (bad := fun _ d => bad d)
    (worse := fun _ d => bad₁ d ∨ bad₂ d) fun _ d _ hne hd => hBad d hne hd
  have h₃ := prob_union_le hρ R₁ D (bad := fun _ d => bad₁ d ∨ bad₂ d)
    (bad₁ := fun _ d => bad₁ d) (bad₂ := fun _ d => bad₂ d) (fun _ _ e => e)
  rw [prob_right_marginal ρ R₁ R₂ D bad₂] at h₃
  have hp := same_name_constraint hρ R₁ D k₁ bits₁
  have hz := same_name_constraint hρ R₂ D k₂ bits₂
  change MixedBlock.prob ρ R₁ D (fun _ w => bad₁ w) ≤ _ at hp
  change MixedBlock.prob ρ R₂ D (fun _ w => bad₂ w) ≤ _ at hz
  linarith only [h₁, h₂, h₃, hp, hz]

end Papers.LowTotalDegree.ProjectionPCPShortClauseTransfer
