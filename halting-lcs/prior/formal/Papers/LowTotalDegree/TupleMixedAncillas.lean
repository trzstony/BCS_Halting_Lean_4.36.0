module

public import Papers.LowTotalDegree.TupleAncillaCompression
public import Papers.LowTotalDegree.BCSHalting.GameDilation
import Mathlib.Tactic

/-! Fixed local ancillas preserve the full Born law on a mixed state. This
bridges the common Naimark dilation to the actual verifier and allows both
output measurements to be compressed back to the exact input density. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix EndToEnd StrategyMatrix Cslib.Quantum
open BCSHalting.VidickDilation
open scoped ComplexOrder Kronecker

variable {A B X Y ι κ n m : Type} [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Adjoin private pure ancillas using one isometry for each party. -/
def attachDensity (ρ : Matrix (ι × κ) (ι × κ) ℂ) (U : Matrix n ι ℂ) (V : Matrix m κ ℂ) :
    Matrix (n × m) (n × m) ℂ :=
  (U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ

omit [DecidableEq ι] [DecidableEq κ] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem attachDensity_pos {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    (U : Matrix n ι ℂ) (V : Matrix m κ ℂ) : (attachDensity ρ U V).PosSemidef :=
  hρ.mul_mul_conjTranspose_same _

omit [DecidableEq n] [DecidableEq m] in
theorem attachDensity_trace (ρ : Matrix (ι × κ) (ι × κ) ℂ) (U : Matrix n ι ℂ)
    (V : Matrix m κ ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (attachDensity ρ U V).trace = ρ.trace := by
  unfold attachDensity
  rw [trace_mul_comm _ (U ⊗ₖ V)ᴴ, ← Matrix.mul_assoc, conjTranspose_kronecker,
    ← mul_kronecker_mul, hU, hV, one_kronecker_one, one_mul]

/-- All outcome events have exactly the same probability after compressing both
measurements to the original spaces. -/
theorem attachDensity_prob (ρ : Matrix (ι × κ) (ι × κ) ℂ) (U : Matrix n ι ℂ)
    (V : Matrix m κ ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (M : POVM A n) (N : POVM B m) (event : A → B → Prop) :
    MixedBlock.prob (attachDensity ρ U V) M N event =
      MixedBlock.prob ρ (compressPOVM U hU M) (compressPOVM V hV N) event := by
  classical
  unfold MixedBlock.prob
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : event a b
  · simp only [h, ite_true]
    have htr : trace ((M.effect a ⊗ₖ N.effect b) * attachDensity ρ U V) =
        trace (((U ⊗ₖ V)ᴴ * ((M.effect a ⊗ₖ N.effect b) * (U ⊗ₖ V))) * ρ) := by
      simp only [attachDensity, ← Matrix.mul_assoc]
      rw [trace_mul_comm _ (U ⊗ₖ V)ᴴ]
      simp only [Matrix.mul_assoc]
    rw [htr, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [compressPOVM, Matrix.mul_assoc]
  · simp [h]

/-- The pinned upstream dilation as a family of local POVMs on one common
enlarged space, with exact labeled original effects after compression. -/
theorem common_local_dilation [DecidableEq A] (a₀ : A) (M : X → POVM A ι) :
    ∃ P : X → POVM A (ι × A), (∀ x, IsProjPOVM (P x)) ∧
      ∀ x, compressPOVM (ancillaEmbed ι a₀) (ancillaEmbed_isometry a₀) (P x) = M x := by
  classical
  obtain ⟨E, hEadj, hE₂, hE₁, hEC⟩ :=
    exists_projective_dilation a₀ (fun x => (M x).posSemidef) (fun x => (M x).sum_effect)
  let P (x : X) : POVM A (ι × A) :=
    ⟨E x, fun a => by
      have h := posSemidef_conjTranspose_mul_self (E x a)
      rw [← star_eq_conjTranspose, hEadj, hE₂] at h
      exact h, hE₁ x⟩
  refine ⟨P, hE₂, fun x => POVM.ext fun a => ?_⟩
  simpa only [compressPOVM, P, Matrix.mul_assoc] using hEC x a

end Papers.LowTotalDegree.Tuple
