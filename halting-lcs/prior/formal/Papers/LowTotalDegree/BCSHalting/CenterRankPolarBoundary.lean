module
public import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationActual
public import Papers.LowTotalDegree.BCSHalting.PrecisionHBoundary
import Mathlib.Tactic

/-! The exact ambient relative commutant controls the simultaneous cost
of replacing the fixed H generators by their direct-sum polar edits. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankPolarBoundary
open Filter Matrix Finset
open TracialMatrixQuotient UniformWordProjections CornerWordTransport
open EffectiveMatrixSOS UniformWordMatrix BlockPolarDefect ALTTracialTransition
open CenterRankExpectationLocalize
open PrecisionHBoundary
open scoped Matrix.Norms.Frobenius BigOperators Topology

variable {S : Type} [Fintype S]
variable {Y : ℕ → Type} [∀ i, Fintype (Y i)]

set_option maxHeartbeats 1000000 in
-- Control the full dependent family of finite-dimensional block decompositions.
theorem exists_from_boundary (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
    (U : S → ALTTracialTransition.Units dim) (Q : ∀ i, Y i → M dim i) (hQ : ∀ i, Partition (Q i))
    (hComm : ∀ σ g, Commute (q dim Ω (unitaryMatrix dim (U g)))
      (q dim Ω (signedBlocks Q hQ σ))) :
    ∃ (v : ∀ i, (s : S) → (y : Y i) → CornerUnitary (Q i y))
      (V : S → ALTTracialTransition.Units dim),
      (∀ i s, (V s i : M dim i) = ∑ y, (v i s y).val) ∧
      Tendsto (fun i => cost (fun g => U g i) (fun g => V g i)) Ω (𝓝 0) := by
  have he (i : ℕ) (s : S) := exists_polar_direct_sum (U s i) (hQ i)
  choose v V hV hEdit using he
  refine ⟨v, fun s i => V i s, hV, ?_⟩
  apply CenterRankExpectationActual.polar_cost_tendsto dim Ω U _
    (fun s i => ∑ y, ‖derivative (U s i).val (Q i y)‖ ^ 2) _ hEdit
  intro s
  have hb := energy_from_commuting_signed Q (Ω : Filter ℕ) hQ U hComm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun i => sum_nonneg (fun y _ => sq_nonneg _))
  intro i
  exact sum_le_sum fun y _ => Finset.single_le_sum
    (f := fun j => ‖derivative (U j i).val (Q i y)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ s)

end Papers.LowTotalDegree.BCSHalting.CenterRankPolarBoundary
