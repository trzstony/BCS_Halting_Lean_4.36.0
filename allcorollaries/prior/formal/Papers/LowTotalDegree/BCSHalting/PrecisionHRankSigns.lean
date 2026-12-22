module

public import Papers.LowTotalDegree.BCSHalting.PrecisionHNormalization
public import Papers.LowTotalDegree.BCSHalting.CenterRankClassNormalizer
import Mathlib.Tactic

/-! Actual rank-model signs are preserved by the selected germ action. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHRankSigns

open Turing Filter Matrix MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills PrecisionTableAction
open PrecisionKilledComponent PrecisionColumnLocal PrecisionCircuitAction PrecisionGermGates
open PrecisionHSelected PrecisionHRootConjugation PrecisionHNormalization
open UniformWordProjections CenterSignRounding CornerCoordinateMatrix CornerWordTransport
open FiniteMatrixSpecialization LocalCenterNormalizer TracialMatrixQuotient TracialQuotientAction
open PrimitiveGaussianCodes (ratValue)
open scoped Topology BigOperators Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a l A s)
variable (H : ∀ i, HGen n → CornerUnitary (cut a l A s C i))

abbrev CornerRing := RingQuotient (dims a l A s C) l

abbrev action := exactAction (dims a l A s C) l C.action

def commutant : Subring (CornerRing a l A s C) :=
  Subring.centralizer (Set.range (Himage a l A s C H))

/-- It suffices to represent each element by a supported contraction
test up to central scalar multiplication. In the usual application the
scalar is a uniform norm bound, so dividing by it keeps commutation. -/
def HasTestRepresentatives : Prop :=
  ∀ x ∈ commutant a l A s C H,
    ∃ (c : CornerRing a l A s C) (X : ∀ i, Test (cut a l A s C i))
      (Z : BSeq (dims a l A s C)),
      (∀ y, Commute y c) ∧ x = c * q _ l Z ∧
      (∀ i, Z.val i = coords (C.coords i) (X i).val) ∧
      (∀ j, Commute (Himage a l A s C H j) (q _ l Z))

abbrev LocalEstimate (η : ℕ → ℝ) :=
  ∀ i (g : Token n (f a) w (k a) i) (j : HGen n) (X : Test (cut a l A s C i)),
    locNorm (cut a l A s C i) ((C.polar i g).val * (H i j).val * (C.polar i g).valᴴ) X.val ^ 2 ≤
      (ratValue h.Cₕ : ℝ) *
        (∑ t, locNorm (cut a l A s C i) (H i t).val X.val ^ 2) + η i

open CenterRankClassInternal TracialCenterSignModule in
/-- Once the selected relative commutant is identified with the actual
internal rank model, normalization preserves its represented signs. -/
theorem preserves_rank_signs [NeBot l] (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (η : ℕ → ℝ) (hη : Tendsto η l (𝓝 0))
    (hLoc : LocalEstimate a l A s C H η) (hRep : HasTestRepresentatives a l A s C H)
    {K : ℕ → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (d₁ d₂ : ∀ i, K i → ℕ) [∀ i j, NeZero (d₁ i j)]
    (T : ∀ i, Matrix (Σ j : K i, Fin (d₁ i j) × Fin (d₂ i j))
        (Σ j : K i, Fin (d₁ i j) × Fin (d₂ i j)) ℂ ≃⋆ₐ[ℂ]
      Matrix (Fin (dims a l A s C i)) (Fin (dims a l A s C i)) ℂ)
    (hInt : HasInternalRankModel (dims a l A s C) d₁ d₂ T l (commutant a l A s C H)) :
    ∀ g x, x ∈ signSubgroup (dims a l A s C) l (CenterRankClassInternal.A _ d₁ d₂ T) →
      C.action g * x * (C.action g)⁻¹ ∈
        signSubgroup (dims a l A s C) l (CenterRankClassInternal.A _ d₁ d₂ T) :=
  CenterRankClassNormalizer.preserves_signs (dims a l A s C) d₁ d₂ T l (commutant a l A s C H)
    C.action hInt (fun g _ hx => action_normalizes a l A s C H hk hp η hη hLoc hRep g hx)

end Papers.LowTotalDegree.BCSHalting.PrecisionHRankSigns
