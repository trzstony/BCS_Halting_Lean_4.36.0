module

public import Papers.LowTotalDegree.BCSHalting.PrecisionColumnSelected
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedDetector
public import Papers.LowTotalDegree.BCSHalting.CornerSelectedCovariance
import Mathlib.Tactic

/-! Detecting-mark survival, exact finite fixed-sign identities and all four
equation-root kills hold in the very same expanding component. The only
sign input is a given representative in the finite center, as supplied by
the separate internal-commutant argument. The same component carries the
uniform column-root slack and any other simultaneous local costs. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionComponentSigns

open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills PrecisionTableAction
open PrecisionKilledComponent PrecisionSelectedDetector PrecisionColumnGerm PrecisionColumnSelected
open CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized UniformWordProjections
open CornerBasisTransfer CornerWordTransport CornerWordLocalEnvelope CornerProjectedBudget
open CornerSignIdentities CornerSelectedCovariance
open WeightedCutBoundary WeightedCutGlobal WeightedCutIteration WeightedAlmostErgodic
open WeightedExpansionMasks TracialUnitaryQuotient SlofstraSixRows
open HaltingGroupWitness (value)
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)

variable {F : Type} [Finite F]

abbrev selector (r : F) (i : ℕ) (τ : ∀ i, F → Token n (f a) w (k a) i) :
    unitary (Matrix (Fin (N a i)) (Fin (N a i)) ℂ) :=
  PrecisionTripleBudget.measured n (a i).unitary (τ i r).val

set_option maxHeartbeats 750000 in
-- Instantiate the dependent corner dimensions and every fixed-sign family together.
theorem exists_component_and_signs [NeBot l] (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (hn : ∀ i y, Q a A s i y ≠ 0)
    (hboundary : Tendsto (fun i => ∑ y, boundary (walk a A i) (s i y)) l (𝓝 0))
    (ex : (i : ℕ) → Finset (Y i))
    {c : ℝ}
    (hex : ∀ i y, y ∉ ex i →
      Expands (μ (A i)) (fun T => boundary (walk a A i) (cutBits T)) c
        (univ.filter (fun j => s i y j = true)))
    (hEx : Tendsto (fun i => WeightedCutGreedy.mass (fun y => mass (Q a A s i y))
      (ex i)) l (𝓝 0))
    (other : (i : ℕ) → Y i → ℝ) (ho : ∀ i y, 0 ≤ other i y)
    (hOtherMean : Tendsto (fun i => ∑ y, mass (Q a A s i y) * other i y) l (𝓝 0))
    (Z : Seqs (N a))
    (hZ : ∀ i y, Commute (Z i : Matrix (Fin (N a i)) (Fin (N a i)) ℂ) (Q a A s i y))
    (hMark : TracialUnitaryQuotient.q l (N a) Z = TracialUnitaryQuotient.q l (N a)
      (fun i => value (a i).unitary (markedWord (n + 1))))
    (τ : ∀ i, F → Token n (f a) w (k a) i) (S T : F → Seqs (N a))
    (hS : ∀ r i y, Commute (S r i : Matrix (Fin (N a i)) (Fin (N a i)) ℂ) (Q a A s i y))
    (hT : ∀ r i y, Commute (T r i : Matrix (Fin (N a i)) (Fin (N a i)) ℂ) (Q a A s i y))
    (hCov : ∀ r, let u := TracialUnitaryQuotient.q l (N a) (fun i => selector a r i τ)
      u * TracialUnitaryQuotient.q l (N a) (S r) =
        TracialUnitaryQuotient.q l (N a) (T r) * u) :
    ∃ (ρ : (i : ℕ) → Y i → ℝ) (C : Component a l A s),
      LocalBound a A s ρ ∧ Tendsto (fun i => ρ i (C.y i)) l (𝓝 0) ∧
      Tendsto (fun i => other i (C.y i)) l (𝓝 0) ∧
      (∀ᶠ i in l, C.y i ∉ ex i) ∧
      (∀ᶠ i in l, Expands (μ (A i)) (fun T => boundary (walk a A i) (cutBits T)) c
        (univ.filter (fun j => s i (C.y i) j = true))) ∧
      Tendsto (fun i => boundary (walk a A i) (s i (C.y i)) /
        cutMass (μ (A i)) (s i (C.y i))) l (𝓝 0) ∧
      (let d := fun i => rank (C.coords i)
       let z := restricted (Q a A s) C.y hp C.coords Z (fun i => hZ i (C.y i))
       TracialUnitaryQuotient.q l d z ≠ 1) ∧
      (∀ r, let d := fun i => rank (C.coords i)
        let v := TracialUnitaryQuotient.q l d
          (fun i => cornerUnitary (C.coords i) (C.polar i (τ i r)))
        let s₀ := restricted (Q a A s) C.y hp C.coords (S r) (fun i => hS r i (C.y i))
        let t₀ := restricted (Q a A s) C.y hp C.coords (T r) (fun i => hT r i (C.y i))
        v * TracialUnitaryQuotient.q l d s₀ * v⁻¹ = TracialUnitaryQuotient.q l d t₀) := by
  classical
  let hF := Fintype.ofFinite F
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  let U (r : F) : Seqs (N a) := fun i => selector a r i τ
  let D := covarianceResidual U S T
  let E := cost (Q a A s) D
  have hE (i : ℕ) (y : Y i) : 0 ≤ E i y :=
    cost_nonneg _ _ _ _ (trace_pos (Q a A s) i y (hp i) (hn i y)).le
  have hEmean := covariance_cost_tendsto l (Q a A s) hp hn U S T hCov
  obtain ⟨ζ, hζ, hD⟩ := detecting_mean a l (Q a A s) Z hp hn hMark
  have htotal : Tendsto (fun i => ∑ y, mass (Q a A s i y) * (E i y + other i y)) l (𝓝 0) := by
    simpa only [mul_add, Finset.sum_add_distrib, add_zero] using hEmean.add hOtherMean
  obtain ⟨ρ, C, hLocal, hSlack, hy, hExpand, hExit, hCombined⟩ :=
    exists_component_with_column_slack a l A s hk hp hn hboundary
      (detect a (Q a A s) Z) (fun i y => E i y + other i y)
      (fun i y => detect_cap a _ Z i y (hp i) (hn i y))
      (fun i y => add_nonneg (hE i y) (ho i y)) ex hex ζ hζ (Eventually.of_forall hD) hEx htotal
  have hCost : Tendsto (fun i => E i (C.y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCombined
      (fun i => hE i (C.y i)) (fun i => le_add_of_nonneg_right (ho i (C.y i)))
  have hOther : Tendsto (fun i => other i (C.y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCombined
      (fun i => ho i (C.y i)) (fun i => le_add_of_nonneg_left (hE i (C.y i)))
  refine ⟨ρ, C, hLocal, hSlack, hOther, hy.mono (fun _ hi => hi.1), hExpand, hExit, ?_, ?_⟩
  · dsimp only
    apply survives l _ _ (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [hy] with i hi
    have hd := detect_measured a (Q a A s) Z i (C.y i) (hp i) (hn i (C.y i))
      (C.coords i) (hZ i (C.y i))
    change 1 / 4 ≤ hsDistance
      (restricted (Q a A s) C.y hp C.coords Z (fun t => hZ t (C.y t)) i) 1
    by_contra! hbad
    have hsq := pow_lt_pow_left₀ hbad (distance_nonneg _ _) (by decide : 2 ≠ 0)
    change hsDistance (restricted (Q a A s) C.y hp C.coords Z
      (fun t => hZ t (C.y t)) i) 1 ^ 2 = _ at hd
    linarith only [hd, hi.2, hsq]
  · intro r
    exact covariance_selected l (Q a A s) C.y hp C.coords (fun i => hn i (C.y i))
      U S T (fun i r => C.polar i (τ i r)) (fun r i => hS r i (C.y i))
      (fun r i => hT r i (C.y i)) C.err C.err_tends (fun i r => C.polar_err i (τ i r)) hCost r

end Papers.LowTotalDegree.BCSHalting.PrecisionComponentSigns
