module

public import Papers.LowTotalDegree.BCSHalting.PrecisionHCoordinateLift
public import Papers.LowTotalDegree.BCSHalting.TracialContractionCoordinates
import Mathlib.Tactic

/-! The verified scalar rescaling and exact corner-coordinate lift
remove the test-representative hypothesis from quotient normalization.
The H polar family is supplied and is never chosen a second time. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHExactNormalization

open Turing Filter Matrix MatrixMachineWitness PrecisionFiniteCompiler PrecisionCountersequence
open PrecisionSelectedKills PrecisionKilledComponent PrecisionColumnLocal PrecisionTableAction
open PrecisionHSelected PrecisionHRootConjugation PrecisionHNormalization PrecisionHCoordinateLift
open CenterSignRounding UniformWordProjections CornerWordTransport PrimitiveGaussianCodes
open CenterRankClassInternal TracialCenterSignModule
open scoped Topology BigOperators Matrix.Norms.Frobenius ComplexOrder

theorem bounded_scaling (d : ℕ → ℕ) : RankContractionScale d := by
  intro Z
  obtain ⟨t, ht, hZ⟩ := TracialContractionCoordinates.exists_scaled_gram d Z
  have hk : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact ⟨(t : ℂ), hk, hZ⟩

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a l A s)
variable (H : ∀ i, HGen n → CornerUnitary (cut a l A s C i))

theorem test_representatives : HasTestRepresentatives a l A s C H :=
  of_bounded_scaling a l A s C H (bounded_scaling (dims a l A s C))

variable [∀ i, Fintype (Y i)]

theorem action_normalizes [NeBot l] (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (η : ℕ → ℝ) (hη : Tendsto η l (𝓝 0))
    (hLoc : LocalEstimate a l A s C H η) :
    ∀ g, Set.MapsTo (action a l A s C g) (commutant a l A s C H) (commutant a l A s C H) :=
  PrecisionHNormalization.action_normalizes a l A s C H hk hp η hη hLoc
    (test_representatives a l A s C H)

theorem preserves_rank_signs [NeBot l] (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (η : ℕ → ℝ) (hη : Tendsto η l (𝓝 0))
    (hLoc : LocalEstimate a l A s C H η)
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
    (test_representatives a l A s C H) d₁ d₂ T hInt

set_option maxHeartbeats 950000 in
-- Apply the quantitative estimate to the particular H polars used downstream.
theorem local_estimate_of_given_polars (hp : ∀ i, Partition (Q a A s i))
    (hn : ∀ i y, Q a A s i y ≠ 0)
    (ρ : (i : ℕ) → Y i → ℝ) (hRaw : RawBound a A s ρ)
    (hρ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (δ : ℕ → ℝ) (hδ : Tendsto δ l (𝓝 0))
    (hH : ∀ i j, ‖(PrecisionHLocal.measuredH (a i).unitary j).val *
      Q a A s i (C.y i) - (H i j).val‖ / Real.sqrt (Q a A s i (C.y i)).trace.re ≤ δ i) :
    ∃ η, Tendsto η l (𝓝 0) ∧ LocalEstimate a l A s C H η := by
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  let D : ℝ := |(ratValue h.Cₕ : ℝ)| * ((hGenerators (n + 1)).length : ℝ)
  refine ⟨(fun i => ρ i (C.y i) + (16 * C.err i + 8 * δ i) + D * (8 * δ i)), ?_, ?_⟩
  · simpa only [mul_zero, add_zero] using (hρ.add
      ((C.err_tends.const_mul (16 : ℝ)).add (hδ.const_mul (8 : ℝ)))).add
        ((hδ.const_mul (8 : ℝ)).const_mul D)
  · intro i g j X
    have ht := CornerProjectedBudget.trace_pos (Q a A s) i (C.y i) (hp i) (hn i (C.y i))
    exact PrecisionHPolarBound.bound_after_polars (a i).unitary ((hp i).pos (C.y i)).isHermitian
      ((hp i).idem (C.y i)) ht g.val j X (C.polar i g) (H i) (ratValue h.Cₕ)
      (ρ i (C.y i)) (C.err i) (δ i) (fun t => hRaw i (C.y i) g.val g.property t X)
      (C.polar_err i g) (hH i)

end Papers.LowTotalDegree.BCSHalting.PrecisionHExactNormalization
