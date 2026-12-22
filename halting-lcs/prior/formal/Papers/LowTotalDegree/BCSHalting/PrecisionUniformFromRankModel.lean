module
public import Papers.LowTotalDegree.BCSHalting.PrecisionRankModelNoCountersequence
import Mathlib.Tactic

/-! Isolate the remaining ambient internality premise from the
quantifier step that produces a single precision for all inputs. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionUniformFromRankModel

open Turing Matrix Filter
open MatrixMachineWitness PrecisionFiniteCompiler PrecisionCountersequence
open PrecisionCountersequenceAction PrecisionCountersequenceGaps PrecisionAmbientCenter
open CenterRankClassInternal PrecisionRankModelNoCountersequence
open TracialGrowingTests PrecisionTupleObstruction
open PrecisionFixedVerifier
open scoped Topology

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

/-- The remaining reconstruction is exactly for the original H commutant;
no property of selected blocks is included in this interface. -/
def AmbientReconstruction (n : ℕ) (h : Bounds n) (M₀ : TM0.Machine Γ Λ) : Prop :=
  ∀ (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ),
    (Ω : Filter ℕ) ≤ atTop →
    ∀ hk : Tendsto (fun i => (a i).k) Ω atTop,
    ∃ (J : ℕ → Type) (jf : ∀ i, Fintype (J i)) (je : ∀ i, DecidableEq (J i))
      (p r : ∀ i, J i → ℕ) (pn : ∀ i j, NeZero (p i j)) (rn : ∀ i j, NeZero (r i j))
      (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (p i j) × Fin (r i j))
        (Σ j : J i, Fin (p i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ]
          Matrix (Fin ((a i).dim)) (Fin ((a i).dim)) ℂ),
      let _ := jf
      let _ := je
      let _ := pn
      let _ := rn
      HasInternalRankModel (dimensions a) p r T Ω
        (hCommutant (matrixRepresentation Ω a hk))

theorem uniform_cutoff (n : ℕ) (h : Bounds n) (M₀ : TM0.Machine Γ Λ)
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card (PrecisionActualSignCovariance.HSign n))
    (hRec : AmbientReconstruction n h M₀) :
    UniformCutoff n h M₀ := by
  by_contra hn
  let a := countersequence n h M₀ hn
  let Ω := precisionUltrafilter
  have hΩ : (Ω : Filter ℕ) ≤ atTop := precisionUltrafilter_le
  have hk : Tendsto (fun i => (a i).k) Ω atTop := countersequence_tendsto n h M₀ hn
  obtain ⟨J, hfin, hdec, p, r, hp, hr', T, hInt⟩ := hRec a Ω hΩ hk
  let _ := hfin
  let _ := hdec
  let _ := hp
  let _ := hr'
  exact impossible_of_ambient_model a Ω p r T hΩ hk hr hInt

end Papers.LowTotalDegree.BCSHalting.PrecisionUniformFromRankModel
