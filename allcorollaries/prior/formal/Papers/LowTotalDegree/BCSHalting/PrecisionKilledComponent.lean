module

public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedKills
import Mathlib.Tactic

/-! Adding the four actual equation-root defects to the existing corner
selection preserves the very same expanding, detecting component. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionKilledComponent

open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills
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

abbrev Q (i : ℕ) (y : Y i) := cutProj (A i) (s i y)
abbrev walk (i : ℕ) := CenterMarkovNormalized.w (A i) (generatorMeasured (a i).unitary)

structure Component where
  y : (i : ℕ) → Y i
  coords : ∀ i, CornerCoordinates (Q a A s i (y i))
  polar : ∀ i, Token n (f a) w (k a) i → CornerUnitary (Q a A s i (y i))
  err : ℕ → ℝ
  err_tends : Tendsto err l (𝓝 0)
  polar_err : ∀ i t, ‖(PrecisionTripleBudget.measured n (a i).unitary t.val :
    Matrix (Fin (N a i)) (Fin (N a i)) ℂ) * Q a A s i (y i) - (polar i t).val‖ /
      Real.sqrt (Q a A s i (y i)).trace.re ≤ err i
  germRep : S l (f a) w → ℕ → MatrixMachineWitness.A
  rep_exact : ∀ x, (germRep x : Germ l MatrixMachineWitness.A) = x.val
  action : ElementaryGermAction.EL (n := Fin (n + 1 + 3)) l (S l (f a) w) →*
    GroupQuotient l (fun i => rank (coords i))
  action_exact : ∀ r : R l (n + 1) (f a) w,
    action (ElementaryGermAction.root l (S l (f a) w) r) =
      TracialUnitaryQuotient.q l (fun i => rank (coords i)) (fun i =>
        read n (f a) w (k a) (fun t => rank (coords t))
          (fun t b => cornerUnitary (coords t) (polar t b)) i
          (ElementaryGermAction.generator l (S l (f a) w) germRep r i))
  kills : ∀ j : Fin 4, action (ElementaryGermAction.root l (S l (f a) w) (equationRoot a l j)) = 1

theorem exists_component (hk : Tendsto (k a) l atTop)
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
    ∃ C : Component a l A s,
      (∀ᶠ i in l, C.y i ∉ ex i ∧ 1 / 8 ≤ d i (C.y i)) ∧
      (∀ᶠ i in l, Expands (μ (A i)) (fun T => boundary (walk a A i) (cutBits T)) c
        (univ.filter (fun j => s i (C.y i) j = true))) ∧
      Tendsto (fun i => boundary (walk a A i) (s i (C.y i)) /
        cutMass (μ (A i)) (s i (C.y i))) l (𝓝 0) ∧
      Tendsto (fun i => other i (C.y i)) l (𝓝 0) := by
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  let K := killCost a (Q a A s)
  have hK (i : ℕ) (y : Y i) : 0 ≤ K i y :=
    cost_nonneg _ _ _ _ (trace_pos (Q a A s) i y (hp i) (hn i y)).le
  have hKmean := killCost_weighted_tendsto a l hk (Q a A s) hp hn
  have hsum : Tendsto (fun i => ∑ y, mass (Q a A s i y) * (other i y + K i y)) l (𝓝 0) := by
    simp only [mul_add, Finset.sum_add_distrib]
    simpa only [add_zero] using hmean.add hKmean
  obtain ⟨y, B, V, ε, hε, hpol, hy, hExpand, hExit, htotal, g, hg, ρ, hρ⟩ :=
    exists_expanding_action l (f a) w (fun i => (a i).hk) hk h (fun i => (a i).unitary)
      (fun i => (a i).passes.1) A s hp hn hboundary d (fun i y => other i y + K i y)
      hd (fun i y => add_nonneg (ho i y) (hK i y)) ex hex ζ hζ hdet hEx hsum
  have hkill : Tendsto (fun i => K i (y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htotal
      (fun i => hK i (y i)) (fun i => le_add_of_nonneg_left (ho i (y i)))
  have hother : Tendsto (fun i => other i (y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htotal
      (fun i => ho i (y i)) (fun i => le_add_of_nonneg_right (hK i (y i)))
  let C : Component a l A s := ⟨y, B, V, ε, hε, hpol, g, hg, ρ, hρ,
    equation_killed_in_selected a l (Q a A s) hp hn y B V ε hε hpol hkill g hg ρ hρ⟩
  exact ⟨C, hy, hExpand, hExit, hother⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionKilledComponent
