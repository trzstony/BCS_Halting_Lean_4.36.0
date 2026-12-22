module
public import Papers.LowTotalDegree.BCSHalting.PrecisionAmbientHModel
public import Papers.LowTotalDegree.BCSHalting.CenterSharedLocalControls
public import Papers.LowTotalDegree.BCSHalting.CenterRankClassInternal
public import Papers.LowTotalDegree.BCSHalting.ALTTheorem24
import Mathlib.Tactic

/-! The H local estimates, polar error, and normalizer test use one scalar
budget on the actual rank-model partition, before any corner selection. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionAmbientSharedH

open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration MatrixSOSKazhdanInputs
open PrecisionCountersequence PrecisionCountersequenceAction PrecisionCountersequenceGaps
open PrecisionAmbientCenter PrecisionAmbientHModel PrecisionHSelected PrecisionHLocal
open PrecisionKilledComponent PrecisionFiniteCompiler
open PrecisionSelectedKills
open CenterRankClassInternal CenterRankClassAlgebra CenterSharedPolars
open CenterRankExpectationActual CenterMarkovBoundary CenterSignRounding
open TracialMatrixQuotient PrecisionHBoundary CornerProjectedBudget
open UniformWordProjections CornerWordTransport UniformWordMatrix
open ALTTracialEnergy ALTActualGapSmoothing ALTLazyOperatorBridge TracialHilbertAction
open EJTracialGap EJPrecisionBounds BlockDiagonalGap
open scoped Matrix.Norms.Frobenius ComplexOrder Topology BigOperators

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable (hk : Tendsto (k a) (Ω : Filter ℕ) atTop)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)]
variable (p r : ∀ i, J i → ℕ) [∀ i j, NeZero (p i j)] [∀ i j, NeZero (r i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (p i j) × Fin (r i j))
  (Σ j : J i, Fin (p i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ]
    Matrix (Fin (N a i)) (Fin (N a i)) ℂ)

local notation "A₀" => CenterRankClassInternal.A (dimensions a) p r T
local notation "Q₀" => PrecisionKilledComponent.Q a A₀
local notation "U₀" => PrecisionAmbientHModel.U a
local notation "L" => (Ω : Filter ℕ)

omit [∀ i j, NeZero (p i j)] [∀ i j, NeZero (r i j)] in
theorem cut_rank_mem (i : ℕ) (s : J i → Bool) :
    cutProj (A₀ i) s ∈ rankAlgebra (p i) (r i) (T i) := by
  unfold cutProj form
  apply Subalgebra.sum_mem
  intro j _
  exact (rankAlgebra (p i) (r i) (T i)).smul_mem (atoms_mem (p i) (r i) (T i) j) _

set_option maxHeartbeats 900000 in
-- Identify the internal model in precisely the compiled H-generator family.
omit [∀ i j, NeZero (p i j)] [∀ i j, NeZero (r i j)] in
theorem model_from_internal
    (hInt : HasInternalRankModel (dimensions a) p r T L
      (hCommutant (matrixRepresentation L a hk))) :
    Model (dimensions a) Ω p r T U₀ := by
  intro x
  rw [← mem_iff_fixed_generators a Ω hk]
  exact hInt x

set_option maxHeartbeats 1300000 in
-- Use the exact normalized energy for the same indexed tuples as the compiler tests.
omit [∀ i j, NeZero (p i j)] in
theorem exists_budget (hΩ : L ≤ atTop)
    (hInt : HasInternalRankModel (dimensions a) p r T L
      (hCommutant (matrixRepresentation L a hk)))
    (s : ∀ i, Y i → J i → Bool)
    (hp : ∀ i, Partition (Q₀ s i)) (hn : ∀ i y, Q₀ s i y ≠ 0) :
    ∃ (v : ∀ i, HGen n → ∀ y, CornerUnitary (Q₀ s i y))
      (ρ raw : ∀ i, Y i → ℝ) (c : ℝ),
      (∀ i y, 0 ≤ ρ i y) ∧ (∀ i y, 0 ≤ raw i y) ∧
      Tendsto (fun i => ∑ y, mass (dimensions a) (Q₀ s) i y *
        (ρ i y + hCost a A₀ s raw i y)) Ω (𝓝 0) ∧
      RawBound a A₀ s raw ∧
      (∀ i y (X : LocalContraction (Q₀ s i y)),
        ‖X.val - E' (dimensions a) p r T i X‖ ^ 2 / (Q₀ s i y).trace.re ≤
          c * (dirichlet (v i) y X / (Q₀ s i y).trace.re) + ρ i y) ∧
      (∀ i y (X : LocalContraction (Q₀ s i y)), E' (dimensions a) p r T i X = X.val →
        dirichlet (v i) y X / (Q₀ s i y).trace.re ≤ ρ i y) ∧
      ∀ i y j, ‖(U₀ j i).val * Q₀ s i y - (v i j y).val‖ /
          Real.sqrt (Q₀ s i y).trace.re ≤
        Real.sqrt (ρ i y) := by
  let _ (i : ℕ) : NeZero (dimensions a i) := ⟨(a i).dim_pos.ne'⟩
  let _ : Nontrivial (L2 (dimensions a) Ω) :=
    ALTTheorem24.completed_nontrivial (dimensions a) Ω (.of_forall fun i => (a i).dim_pos)
  let κ := gapCoeff (S := HLetter (n + 1)) (hFactor n)
  have hB : (1 : ℝ) ≤ hFactor n := by
    have hNat : 1 ≤ hFactor n := by unfold hFactor diagonalMajorant; omega
    exact_mod_cast hNat
  have hκ : 0 < κ := gapCoeff_pos (zero_lt_one.trans_le hB)
  have hκ' : κ ≤ 1 := gapCoeff_le_one hB
  have hg := whole_gap_of_complement (dimensions a) Ω U₀ κ (gap_indexed a Ω hk)
  have hInt' := model_from_internal a Ω hk p r T hInt
  have hMem (i : ℕ) (y : Y i) : Q₀ s i y ∈ rankAlgebra (p i) (r i) (T i) :=
    cut_rank_mem a p r T i (s i y)
  have hpos (i : ℕ) (y : Y i) : 0 < (Q₀ s i y).trace.re :=
    CornerProjectedBudget.trace_pos (Q₀ s) i y (hp i) (hn i y)
  obtain ⟨v, ρ, hρ, hlim, hnear, hrev, hEdit⟩ := CenterSharedLocalControls.exists_controls
    (dimensions a) Ω p r T U₀ (Q₀ s) hp hpos hMem κ hκ hκ' hΩ hg hInt'
  have hComm (σ : ∀ i, Y i → Bool) (g : HGen n) :
      Commute (q (dimensions a) Ω (unitaryMatrix _ (U₀ g)))
        (q (dimensions a) Ω (signedBlocks (Q₀ s) hp σ)) := by
    apply (hInt' _).2 ⟨_, ?_, rfl⟩ g
    intro i
    change weighted (Q₀ s i) (fun y => Cslib.BitString.signVal (σ i y)) ∈ _
    unfold weighted
    apply Subalgebra.sum_mem
    intro y _
    rw [← Complex.coe_smul]
    exact (rankAlgebra (p i) (r i) (T i)).smul_mem (hMem i y) _
  have hEn := energy_from_commuting_signed (Q₀ s) L hp U₀ hComm
  obtain ⟨raw, hraw, hRaw, _, hCost⟩ :=
    PrecisionHSelected.exists_cost a L A₀ s hk hp hn hEn
  refine ⟨v, ρ, raw, _, hρ, hraw, ?_, hRaw, hnear, hrev, hEdit⟩
  simp only [mul_add, sum_add_distrib]
  simpa only [add_zero, CornerWordLocalEnvelope.mass, Fintype.card_fin] using hlim.add hCost

end Papers.LowTotalDegree.BCSHalting.PrecisionAmbientSharedH
