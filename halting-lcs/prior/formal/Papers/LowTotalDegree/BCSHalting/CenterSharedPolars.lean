module
public import Papers.LowTotalDegree.BCSHalting.CenterRankPolarBoundary
public import Papers.LowTotalDegree.BCSHalting.NormalizedBlockGap
import Mathlib.Tactic

/-! One and the same fixed-generator polar table is used for both
local commutant estimates and localized normalizer tests. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterSharedPolars

open Matrix Filter Finset
open TracialMatrixQuotient UniformWordProjections CornerWordTransport
open BlockDiagonalContractions BlockDiagonalEnergy PolarCornerBothSides
open EffectiveMatrixSOS UniformWordMatrix BlockPolarDefect PrecisionHBoundary
open CenterRankExpectationActual CenterRankExpectationLocalize SlofstraSixRows
open scoped Matrix.Norms.Frobenius ComplexOrder BigOperators Topology

variable {S : Type} [Fintype S]
variable {Y : ℕ → Type} [∀ i, Fintype (Y i)]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

abbrev rank (Q : ∀ i, Y i → M dim i) (i : ℕ) (y : Y i) := (Q i y).trace.re
abbrev mass (Q : ∀ i, Y i → M dim i) (i : ℕ) (y : Y i) := rank dim Q i y / (dim i : ℝ)

def editSquared (U : S → ALTTracialTransition.Units dim) (Q : ∀ i, Y i → M dim i)
    (v : ∀ i, S → ∀ y, CornerUnitary (Q i y)) (i : ℕ) (y : Y i) :=
  (∑ s, ‖(U s i).val * Q i y - (v i s y).val‖ ^ 2) / rank dim Q i y

set_option maxHeartbeats 1000000 in
-- Keep exact finite weighted cuts and the original trace normalization together.
theorem exists_shared (U : S → ALTTracialTransition.Units dim) (Q : ∀ i, Y i → M dim i)
    (hQ : ∀ i, Partition (Q i)) (hpos : ∀ i y, 0 < rank dim Q i y)
    (hComm : ∀ σ g, Commute (q dim Ω (unitaryMatrix dim (U g)))
      (q dim Ω (signedBlocks Q hQ σ))) :
    ∃ (v : ∀ i, S → ∀ y, CornerUnitary (Q i y))
      (V : S → ALTTracialTransition.Units dim),
      (∀ i s, (V s i : M dim i) = ∑ y, (v i s y).val) ∧
      Tendsto (fun i => cost (fun g => U g i) (fun g => V g i)) Ω (𝓝 0) ∧
      (∀ i y, 0 ≤ editSquared dim U Q v i y) ∧
      Tendsto (fun i => ∑ y, mass dim Q i y * editSquared dim U Q v i y) Ω (𝓝 0) ∧
      ∀ i y s, ‖(U s i).val * Q i y - (v i s y).val‖ / Real.sqrt (rank dim Q i y) ≤
        Real.sqrt (editSquared dim U Q v i y) := by
  have hp (i : ℕ) (s : S) (y : Y i) := exists_both_errors (U s i) (Q i y)
    ((hQ i).pos y).isHermitian ((hQ i).idem y)
  choose v hv _ using hp
  let V (s : S) (i : ℕ) : unitary (M dim i) := ⟨_, assembled_unitary (hQ i) (v i s)⟩
  have hV (s : S) (i : ℕ) : (V s i : M dim i) = ∑ y, (v i s y).val := rfl
  have hbound := energy_from_commuting_signed Q (Ω : Filter ℕ) hQ U hComm
  have hpart (s : S) :
      Tendsto (fun i => ∑ y, ‖derivative (U s i).val (Q i y)‖ ^ 2) Ω (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun i => sum_nonneg fun y _ => sq_nonneg _)
    intro i
    apply sum_le_sum
    intro y _
    exact single_le_sum (f := fun j => ‖derivative (U j i).val (Q i y)‖ ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ s)
  refine ⟨v, V, fun i s => hV s i, ?_, ?_, ?_, ?_⟩
  · apply polar_cost_tendsto dim Ω U V _ hpart
    intro i s
    rw [hsDistance, hV, div_pow, block_polar_error_sq (U s i) (hQ i)]
    simp_rw [norm_derivative, div_pow, sum_div]
    exact sum_le_sum fun y _ => div_le_div_of_nonneg_right (hv i s y) (sq_nonneg _)
  · intro i y
    apply div_nonneg (sum_nonneg fun j _ => sq_nonneg _) (hpos i y).le
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    · intro i
      exact sum_nonneg fun y _ => mul_nonneg (div_nonneg (hpos i y).le (by positivity))
        (div_nonneg (sum_nonneg fun j _ => sq_nonneg _) (hpos i y).le)
    · intro i
      apply sum_le_sum
      intro y _
      have he : mass dim Q i y * editSquared dim U Q v i y =
          (∑ s, ‖(U s i).val * Q i y - (v i s y).val‖ ^ 2) / (dim i : ℝ) := by
        unfold editSquared
        dsimp [mass]
        field_simp [(hpos i y).ne']
      rw [he, sum_div]
      apply sum_le_sum
      intro s _
      rw [norm_derivative, Fintype.card_fin, div_pow,
        Real.sq_sqrt (by positivity : 0 ≤ (dim i : ℝ))]
      exact div_le_div_of_nonneg_right (hv i s y) (by positivity)
  · intro i y s
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt (hpos i y).le]
    exact div_le_div_of_nonneg_right
      (single_le_sum (f := fun j => ‖(U j i).val * Q i y - (v i j y).val‖ ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ s)) (hpos i y).le

end Papers.LowTotalDegree.BCSHalting.CenterSharedPolars
