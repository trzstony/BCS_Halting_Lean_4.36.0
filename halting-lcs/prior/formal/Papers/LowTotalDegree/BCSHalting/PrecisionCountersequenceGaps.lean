module

public import Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceAction
public import Papers.LowTotalDegree.BCSHalting.EJTracialGap
import Mathlib.Tactic

/-! In the original tracial limit of a nonhalting countersequence, the
literal H, P and P₁ finite coordinate families all have the spectral
gap needed by the actual ALT/lazy construction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceGaps

open Turing Filter MatrixMachineWitness MatrixGroupGeneration MatrixRationalSOSSearch
open MatrixSOSKazhdanInputs EJPrecisionBounds
open PrecisionCountersequence PrecisionCountersequenceAction EJTracialGap
open ALTTracialTransition ALTTracialEnergy ALTActualGapSmoothing
open TracialHilbertAction HilbertFixedProjection TracialUnitaryQuotient
open HaltingGroupWitness (value)
open scoped Topology

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M)

abbrev dimensions : ℕ → ℕ := fun i => (a i).dim

theorem group_le_generated {S : Type} (label : S → Letter (n + 1)) :
    group (n + 1) label ≤ Generated (n + 1) := by
  apply (Subgroup.closure_le _).2
  rintro _ ⟨s, rfl⟩
  exact Subgroup.subset_closure ⟨label s, rfl⟩

def alphabetRepresentation {S : Type} (Ω : Ultrafilter ℕ)
    (hk : Tendsto (fun i => (a i).k) Ω atTop) (label : S → Letter (n + 1)) :
    group (n + 1) label →* QuotUnits (dimensions a) Ω :=
  (representation (↑Ω : Filter ℕ) a hk).comp (Subgroup.inclusion (group_le_generated label))

def family {S : Type} (label : S → Letter (n + 1)) (s : S) : Units (dimensions a) :=
  fun i => (a i).unitary (label s)

theorem alphabetRepresentation_gen {S : Type} (Ω : Ultrafilter ℕ)
    (hk : Tendsto (fun i => (a i).k) Ω atTop) (label : S → Letter (n + 1)) (s : S) :
    alphabetRepresentation a Ω hk label (denote (n + 1) label [(s, false)]) =
      q (↑Ω : Filter ℕ) (dimensions a) (family a label s) := by
  change representation (↑Ω : Filter ℕ) a hk (wordElement (n + 1) [(label s, false)]) = _
  rw [representation_word]
  unfold wordImage
  congr 1
  funext i
  simp [family]

theorem alphabet_spectral_gap {S : Type} [Fintype S] [Nonempty S] (Ω : Ultrafilter ℕ)
    (hk : Tendsto (fun i => (a i).k) Ω atTop) (label : S → Letter (n + 1))
    (B : ℝ) (hB : 0 < B)
    (hDisplacement : ∀ (π : group (n + 1) label →*
        L2 (dimensions a) Ω ≃ₗᵢ[ℂ] L2 (dimensions a) Ω),
      ∀ x δ, 0 ≤ δ →
        (∀ s, ‖π (denote (n + 1) label [(s, false)]) x - x‖ ≤ δ) →
        ∀ g, ‖π g x - x‖ ≤ B * δ) :
    ∀ x ∈ (fixedSubspace (isoFamily (dimensions a) Ω (family a label)))ᗮ,
      gapCoeff (S := S) B * ‖x‖ ^ 2 ≤ completedEnergy (dimensions a) Ω (family a label) x :=
  actual_gap (dimensions a) Ω (alphabetRepresentation a Ω hk label)
    (fun s => denote (n + 1) label [(s, false)]) (family a label)
    (alphabetRepresentation_gen a Ω hk label) B hB
    (hDisplacement (completedIso (dimensions a) Ω (alphabetRepresentation a Ω hk label)))

private def sP (n : ℕ) : POneLetter (n + 1) := by
  let i : Fin ((n + 1) + 3) := ⟨0, by omega⟩
  let j : Fin ((n + 1) + 3) := ⟨1, by omega⟩
  exact ⟨(⟨(i, j), by intro e; have hp := congrArg Fin.val e; simp [i, j] at hp⟩, 0),
    by intro e; have hp := congrArg Fin.val e; simp [j] at hp⟩

instance : Nonempty (POneLetter (n + 1)) := ⟨sP n⟩
instance : Nonempty (PLetter (n + 1)) := ⟨(sP n).val⟩
instance : Nonempty (HLetter (n + 1)) := ⟨.inr (.inr 0)⟩

theorem p_gap (Ω : Ultrafilter ℕ) (hk : Tendsto (fun i => (a i).k) Ω atTop) :
    ∀ x ∈ (fixedSubspace (isoFamily (dimensions a) Ω (family a (pLabel (n + 1)))))ᗮ,
      gapCoeff (S := PLetter (n + 1)) (pFactor n) * ‖x‖ ^ 2 ≤
        completedEnergy (dimensions a) Ω (family a (pLabel (n + 1))) x := by
  apply alphabet_spectral_gap a Ω hk (pLabel (n + 1)) (pFactor n)
  · unfold pFactor diagonalMajorant
    positivity
  · intro π x δ hδ hgen g
    exact (EJMachineDisplacement.p_uniform (n + 1) π x δ hgen g).trans
      (mul_le_mul_of_nonneg_right (p_le_factor n) hδ)

theorem pOne_gap (Ω : Ultrafilter ℕ) (hk : Tendsto (fun i => (a i).k) Ω atTop) :
    ∀ x ∈ (fixedSubspace (isoFamily (dimensions a) Ω (family a (pOneLabel (n + 1)))))ᗮ,
      gapCoeff (S := POneLetter (n + 1)) (pOneFactor n) * ‖x‖ ^ 2 ≤
        completedEnergy (dimensions a) Ω (family a (pOneLabel (n + 1))) x := by
  apply alphabet_spectral_gap a Ω hk (pOneLabel (n + 1)) (pOneFactor n)
  · unfold pOneFactor diagonalMajorant
    positivity
  · intro π x δ hδ hgen g
    exact (EJPOneDisplacement.pOne_uniform n π x δ hgen g).trans
      (mul_le_mul_of_nonneg_right (pOne_le_factor n) hδ)

theorem h_gap (Ω : Ultrafilter ℕ) (hk : Tendsto (fun i => (a i).k) Ω atTop) :
    ∀ x ∈ (fixedSubspace (isoFamily (dimensions a) Ω (family a (hLabel (n + 1)))))ᗮ,
      gapCoeff (S := HLetter (n + 1)) (hFactor n) * ‖x‖ ^ 2 ≤
        completedEnergy (dimensions a) Ω (family a (hLabel (n + 1))) x := by
  apply alphabet_spectral_gap a Ω hk (hLabel (n + 1)) (hFactor n)
  · unfold hFactor diagonalMajorant
    positivity
  · intro π x δ hδ hgen g
    exact (EJMachineDisplacement.h_uniform (n + 1) π x δ hgen g).trans
      (mul_le_mul_of_nonneg_right (h_le_factor n) hδ)

end Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceGaps
