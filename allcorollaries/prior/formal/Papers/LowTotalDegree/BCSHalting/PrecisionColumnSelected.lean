module

public import Papers.LowTotalDegree.BCSHalting.PrecisionColumnGerm
import Mathlib.Tactic

/-! Simultaneous localization of the growing column-root bound,
expansion, detection, all four equation-root kills, and an arbitrary
additional finite covariance or commutant cost. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionColumnSelected

open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills
open PrecisionKilledComponent PrecisionColumnGerm
open PrecisionExpandedCenter PrecisionCircuitAction PrecisionPolarAction PrecisionTableAction
open CenterSignRounding CenterMarkovBoundary UniformWordProjections PrecisionWorstWords
open CornerBasisTransfer CornerWordTransport CornerWordLocalEnvelope CornerProjectedBudget
open WeightedCutBoundary WeightedCutIteration WeightedAlmostErgodic WeightedExpansionMasks
open WeightedCutGlobal CenterMarkovNormalized
open TracialUnitaryQuotient
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)

theorem exists_component_with_column_slack (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (hn : ∀ i y, Q a A s i y ≠ 0)
    (hboundary : Tendsto (fun i => ∑ y, boundary (walk a A i) (s i y)) l (𝓝 0))
    (d other : (i : ℕ) → Y i → ℝ) (hd : ∀ i y, d i y ≤ 4)
    (ho : ∀ i y, 0 ≤ other i y) (ex : (i : ℕ) → Finset (Y i))
    {c : ℝ}
    (hex : ∀ i y, y ∉ ex i →
      Expands (μ (A i)) (fun T => boundary (walk a A i) (cutBits T)) c
        (univ.filter (fun j => s i y j = true)))
    (ζ : ℕ → ℝ) (hζ : Tendsto ζ l (𝓝 0))
    (hdet : ∀ᶠ i in l, 1 / 4 - ζ i ≤ ∑ y, mass (Q a A s i y) * d i y)
    (hEx : Tendsto (fun i => WeightedCutGreedy.mass (fun y => mass (Q a A s i y))
      (ex i)) l (𝓝 0))
    (hmean : Tendsto (fun i => ∑ y, mass (Q a A s i y) * other i y) l (𝓝 0)) :
    ∃ (ρ : (i : ℕ) → Y i → ℝ) (C : Component a l A s),
      LocalBound a A s ρ ∧ Tendsto (fun i => ρ i (C.y i)) l (𝓝 0) ∧
      (∀ᶠ i in l, C.y i ∉ ex i ∧ 1 / 8 ≤ d i (C.y i)) ∧
      (∀ᶠ i in l, Expands (μ (A i)) (fun T => boundary (walk a A i) (cutBits T)) c
        (univ.filter (fun j => s i (C.y i) j = true))) ∧
      Tendsto (fun i => boundary (walk a A i) (s i (C.y i)) /
        cutMass (μ (A i)) (s i (C.y i))) l (𝓝 0) ∧
      Tendsto (fun i => other i (C.y i)) l (𝓝 0) := by
  obtain ⟨ρ, hρ, hρmean, hloc⟩ := exists_uniform_slack a l A s hk hp hn
  have hsum : Tendsto (fun i => ∑ y, mass (Q a A s i y) * (other i y + ρ i y)) l (𝓝 0) := by
    simpa only [mul_add, Finset.sum_add_distrib, add_zero] using hmean.add hρmean
  obtain ⟨C, hY, hExpand, hExit, hBoth⟩ :=
    exists_component a l A s hk hp hn hboundary d (fun i y => other i y + ρ i y) hd
      (fun i y => add_nonneg (ho i y) (hρ i y)) ex hex ζ hζ hdet hEx hsum
  have hRho : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBoth
      (fun i => hρ i (C.y i)) (fun i => le_add_of_nonneg_left (ho i (C.y i)))
  have hOther : Tendsto (fun i => other i (C.y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBoth
      (fun i => ho i (C.y i)) (fun i => le_add_of_nonneg_right (hρ i (C.y i)))
  exact ⟨ρ, C, hloc, hRho, hY, hExpand, hExit, hOther⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionColumnSelected
