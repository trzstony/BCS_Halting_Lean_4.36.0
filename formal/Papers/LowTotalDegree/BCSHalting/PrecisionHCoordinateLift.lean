module

public import Papers.LowTotalDegree.BCSHalting.PrecisionHTestRepresentatives
public import Papers.LowTotalDegree.BCSHalting.CornerCoefficientTestLift
public import Papers.LowTotalDegree.BCSHalting.PrecisionHRankSigns
import Mathlib.Tactic

/-! Use the existing exact inflation of arbitrary rank-coordinate
contractions to build the supported test representatives required by
the selected H-centralizer normalizer. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHCoordinateLift

open Turing Filter Matrix MatrixMachineWitness PrecisionFiniteCompiler PrecisionCountersequence
open PrecisionSelectedKills PrecisionKilledComponent PrecisionColumnLocal
open PrecisionHSelected PrecisionHRootConjugation PrecisionHNormalization
open PrecisionHTestRepresentatives
open CenterSignRounding CornerCoordinateMatrix CornerWordTransport TracialMatrixQuotient
open scoped Topology ComplexOrder

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a l A s)
variable (H : ∀ i, HGen n → CornerUnitary (cut a l A s C i))

set_option maxHeartbeats 950000 in
-- The quotient retains exactly the original rank-coordinate representative.
theorem of_rank_contractions
    (hContract : ∀ x ∈ commutant a l A s C H, ∃ (k : ℂ) (_ : k ≠ 0)
      (Z : BSeq (dims a l A s C)),
        q _ l Z = algebraMap ℂ (CornerRing a l A s C) k * x ∧
          ∀ i, (1 - (Z.val i)ᴴ * Z.val i).PosSemidef ∧ (1 - Z.val i * (Z.val i)ᴴ).PosSemidef) :
    HasTestRepresentatives a l A s C H := by
  apply of_scaled_lift a l A s C H
  intro x hx
  obtain ⟨k, hk, Z, hz, hZ⟩ := hContract x hx
  let X (i : ℕ) : Test (cut a l A s C i) :=
    CornerCoefficientTestLift.of_contraction (C.coords i) (Z.val i) (hZ i).1 (hZ i).2
  refine ⟨k, hk, X, Z, hz, fun i => ?_⟩
  exact (CornerCoefficientTestLift.of_contraction_coords (C.coords i) (Z.val i) (hZ i).1
    (hZ i).2).symm

def RankContractionScale (d : ℕ → ℕ) : Prop :=
  ∀ Y : BSeq d, ∃ k : ℂ, k ≠ 0 ∧ ∀ i,
    let Z := k • Y.val i
    (1 - Zᴴ * Z).PosSemidef ∧ (1 - Z * Zᴴ).PosSemidef

set_option synthInstance.maxHeartbeats 280000 in
-- Resolve the scalar structure of the dependent bounded sequences.
set_option maxHeartbeats 1000000 in
-- Compare the scaled bounded sequence with its exact quotient class.
theorem of_bounded_scaling (hScale : RankContractionScale (dims a l A s C)) :
    HasTestRepresentatives a l A s C H := by
  apply of_rank_contractions a l A s C H
  intro x _
  obtain ⟨Y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨k, hk, hY⟩ := hScale Y
  let d := dims a l A s C
  let Z : BSeq d := k • Y
  have hmap : q d l (algebraMap ℂ (BSeq d) k) = algebraMap ℂ (RingQuotient d l) k := rfl
  refine ⟨k, hk, Z, ?_, hY⟩
  change q d l (k • Y) = algebraMap ℂ (RingQuotient d l) k * q d l Y
  rw [Algebra.smul_def, (q d l).map_mul, hmap]

open CenterRankClassInternal TracialCenterSignModule UniformWordProjections in
/-- Bounded-sequence contraction scaling removes the separate local
test-representative hypothesis from the actual rank-sign bridge. -/
theorem preserves_rank_signs_of_bounded_scaling [NeBot l] [∀ i, Fintype (Y i)]
    (hk : Tendsto (k a) l atTop) (hp : ∀ i, Partition (Q a A s i))
    (η : ℕ → ℝ) (hη : Tendsto η l (𝓝 0)) (hLoc : LocalEstimate a l A s C H η)
    (hScale : RankContractionScale (dims a l A s C))
    {K : ℕ → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (d₁ d₂ : ∀ i, K i → ℕ) [∀ i j, NeZero (d₁ i j)]
    (T : ∀ i, Matrix (Σ j : K i, Fin (d₁ i j) × Fin (d₂ i j))
        (Σ j : K i, Fin (d₁ i j) × Fin (d₂ i j)) ℂ ≃⋆ₐ[ℂ]
      Matrix (Fin (dims a l A s C i)) (Fin (dims a l A s C i)) ℂ)
    (hInt : HasInternalRankModel (dims a l A s C) d₁ d₂ T l (commutant a l A s C H)) :
    ∀ g x, x ∈ signSubgroup (dims a l A s C) l (CenterRankClassInternal.A _ d₁ d₂ T) →
      C.action g * x * (C.action g)⁻¹ ∈
        signSubgroup (dims a l A s C) l (CenterRankClassInternal.A _ d₁ d₂ T) :=
  PrecisionHRankSigns.preserves_rank_signs a l A s C H hk hp η hη hLoc
    (of_bounded_scaling a l A s C H hScale) d₁ d₂ T hInt

end Papers.LowTotalDegree.BCSHalting.PrecisionHCoordinateLift
