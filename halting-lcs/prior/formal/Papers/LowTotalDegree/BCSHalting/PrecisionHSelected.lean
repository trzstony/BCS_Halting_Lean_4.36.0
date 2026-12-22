module

public import Papers.LowTotalDegree.BCSHalting.PrecisionHPolar
public import Papers.LowTotalDegree.BCSHalting.PrecisionKilledComponent
import Mathlib.Tactic

/-! A single additional component cost controls both the uniform raw
H-conjugation slack and the local H-generator polar replacements. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHSelected

open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills
open PrecisionKilledComponent PrecisionHLocal PrecisionHPolar PrecisionColumnLocal
open UniformWordMatrix CornerWordLocalEnvelope UniformWordProjections
open CenterSignRounding CornerWordTransport PrimitiveGaussianCodes
open scoped Topology BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)

abbrev HGen (n : ℕ) := Fin (hGenerators (n + 1)).length

def RawBound (ρ : (i : ℕ) → Y i → ℝ) : Prop :=
  ∀ i y (g : HaltingGroupWitness.Word (PLetter (n + 1))),
    g ∈ (setup n (k a i) (f a i) (w i)).top → ∀ j (X : Test (Q a A s i y)),
      PrecisionHLocal.localErr (a i).unitary (ratValue h.Cₕ) g j X.val ≤ mass (Q a A s i y) * ρ i y

def hCost (ρ : (i : ℕ) → Y i → ℝ) (i : ℕ) (y : Y i) : ℝ :=
  ρ i y + polarCost (a i).unitary (Q a A s i y)

omit [∀ i, Nonempty (Y i)] in
/-- Weighted H boundary control can be proved independently of the
finite local commutant. This theorem only consumes its actual energy. -/
theorem exists_cost (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (hn : ∀ i y, Q a A s i y ≠ 0)
    (hEnergy : Tendsto (fun i => ∑ y, ∑ j : HGen n,
      ‖derivative (measuredH (a i).unitary j).val (Q a A s i y)‖ ^ 2) l (𝓝 0)) :
    ∃ ρ, (∀ i y, 0 ≤ ρ i y) ∧ RawBound a A s ρ ∧
      (∀ i y, 0 ≤ hCost a A s ρ i y) ∧
      Tendsto (fun i => ∑ y, mass (Q a A s i y) * hCost a A s ρ i y) l (𝓝 0) := by
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  have hh (i : ℕ) := PrecisionHLocal.exists_local_slack (a i).hk (f a i) (w i) h
    (a i).unitary (a i).passes.1 (hp i)
    (fun y => mass_pos ((hp i).pos y).isHermitian ((hp i).idem y) (hn i y))
  choose ρ hρ hsum hlocal using hh
  have ht : Tendsto (fun i => 9 / (k a i : ℝ)) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk)).const_mul (9 : ℝ)
  have hSlack : Tendsto (fun i => ∑ y, mass (Q a A s i y) * ρ i y) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => sum_nonneg fun y _ => mul_nonneg
        (mass_pos ((hp i).pos y).isHermitian ((hp i).idem y) (hn i y)).le (hρ i y)) hsum
  have hpola : Tendsto (fun i => ∑ y, mass (Q a A s i y) *
      polarCost (a i).unitary (Q a A s i y)) l (𝓝 0) := by
    apply hEnergy.congr
    intro i
    exact (weighted_polarCost (a i).unitary _ (fun y =>
      CornerProjectedBudget.trace_pos (Q a A s) i y (hp i) (hn i y))).symm
  refine ⟨ρ, hρ, hlocal, fun i y => add_nonneg (hρ i y) (polarCost_nonneg _ _), ?_⟩
  simpa only [hCost, mul_add, Finset.sum_add_distrib, add_zero] using hSlack.add hpola

omit [∀ i, Nonempty (Y i)] in
/-- The polars are chosen after fixing the component, without selecting
a second component or comparing their ranks across different cuts. -/
theorem selected_h_polars (C : Component a l A s) (hp : ∀ i, Partition (Q a A s i))
    (ρ : (i : ℕ) → Y i → ℝ) (hρ : ∀ i y, 0 ≤ ρ i y)
    (hc : Tendsto (fun i => hCost a A s ρ i (C.y i)) l (𝓝 0)) :
    Tendsto (fun i => ρ i (C.y i)) l (𝓝 0) ∧
    ∃ (V : ∀ i, HGen n → CornerUnitary (Q a A s i (C.y i))) (ε : ℕ → ℝ),
      Tendsto ε l (𝓝 0) ∧
      ∀ i j, ‖(measuredH (a i).unitary j).val * Q a A s i (C.y i) - (V i j).val‖ /
        Real.sqrt (Q a A s i (C.y i)).trace.re ≤ ε i := by
  have hSlack : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun i => hρ i (C.y i))
      (fun i => le_add_of_nonneg_right (polarCost_nonneg _ _))
  have hpola : Tendsto (fun i => polarCost (a i).unitary (Q a A s i (C.y i))) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun i => polarCost_nonneg _ _)
      (fun i => le_add_of_nonneg_left (hρ i (C.y i)))
  have he (i : ℕ) := exists_h_polars (a i).unitary (Q a A s i (C.y i))
    ((hp i).pos (C.y i)).isHermitian ((hp i).idem (C.y i))
  choose V hV using he
  refine ⟨hSlack, V, (fun i => Real.sqrt (polarCost (a i).unitary (Q a A s i (C.y i)))), ?_, hV⟩
  simpa only [Real.sqrt_zero] using hpola.sqrt

end Papers.LowTotalDegree.BCSHalting.PrecisionHSelected
