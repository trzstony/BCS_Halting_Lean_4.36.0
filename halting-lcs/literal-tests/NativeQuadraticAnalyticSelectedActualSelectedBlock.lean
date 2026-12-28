import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualCornerErrorsChain
import Papers.LowTotalDegree.BCSHalting.DetectingComponent

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

/-! Exact finite Step 5. The boundary numerator is deliberately external:
this wrapper applies to the genuine center walk without replacing it.
The literal five-family and actual chain costs are kept under their
coefficient laws. -/
namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests

open Matrix Finset
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport
open HaltingLCSCornerBoundary UniformWordProjections
open HaltingGroupWitness (value)

noncomputable section

variable {n Y : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype Y]
local notation "M" => Matrix n n ℂ

def markerAt (q : M) (W : unitary M) : ℝ := atCorner q ((W : M) - 1) ‖q‖ ^ 2

def markerGlobal (W : unitary M) : ℝ := ‖(W : M) - 1‖ ^ 2 / (Fintype.card n : ℝ)

theorem partition_mass_sum {q : Y → M} (hq : Partition q) :
    (∑ y, mass (q y)) = 1 := by
  unfold mass
  rw [← sum_div, ← Complex.re_sum, ← Matrix.trace_sum, hq.sum_eq, Matrix.trace_one]
  have h : (Fintype.card n : ℝ) ≠ 0 := by positivity
  simp [h]

theorem partition_mass_pos {q : Y → M} (hq : Partition q) (y : Y) (hne : q y ≠ 0) :
    0 < mass (q y) := by
  rw [mass_eq_frobenius (q y) (hq.pos y).isHermitian (hq.idem y)]
  exact div_pos (pow_pos (norm_pos_iff.mpr hne) _) (by positivity)

omit [Nonempty n] in
theorem markerAt_le_four (q : M) (hq : q ≠ 0) (W : unitary M) :
    markerAt q W ≤ 4 := by
  have h : atCorner q ((W : M) - 1) ‖q‖ ≤ 2 := by
    simpa using corner_diff_le_two q hq W 1
  have hs := pow_le_pow_left₀ (show 0 ≤ atCorner q ((W : M) - 1) ‖q‖ from by
    unfold atCorner; positivity) h 2
  norm_num at hs
  exact hs

theorem marker_decomposition (q : Y → M) (hq : Partition q) (hn : ∀ y, q y ≠ 0)
    (W : unitary M) : (∑ y, mass (q y) * markerAt (q y) W) = markerGlobal W :=
  projected_corner_mass q hq hn ((W : M) - 1)

variable (T : Spec) (r : ℕ) (hr : 4 < r)

def literalCornerBudget (U : Names T r hr → unitary M) (q : M) : ℝ :=
  literalMean T r hr (fun a => atCorner q (rawDefect T r hr U a) ‖q‖ ^ 2)

def literalGlobalBudget (U : Names T r hr → unitary M) : ℝ :=
  literalMean T r hr (fun a => ‖rawDefect T r hr U a‖ ^ 2 / (Fintype.card n : ℝ))

def chainCornerBudget (U : Names T r hr → unitary M) (q : M) (p : Chain r hr) : ℝ :=
  𝔼 z : (firstLaw T).Seed × (firstLaw T).Seed,
    atCorner q (chainDifference T r hr U p z.1 z.2) ‖q‖ ^ 2

def fullBlockBudget (U : Names T r hr → unitary M)
    (q : M) (boundary extra : ℝ) : ℝ :=
  boundary / mass q + literalCornerBudget T r hr U q +
    (∑ p : Chain r hr, chainCornerBudget T r hr U q p) + extra

omit [Nonempty n] in
theorem literalCornerBudget_nonneg (U : Names T r hr → unitary M) (q : M) :
    0 ≤ literalCornerBudget T r hr U q :=
  literalMean_nonneg T r hr _ (fun _ => sq_nonneg _)

omit [Nonempty n] in
theorem chainCornerBudget_nonneg (U : Names T r hr → unitary M) (q : M) (p : Chain r hr) :
    0 ≤ chainCornerBudget T r hr U q p :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

omit [Nonempty n] in
theorem fullBlockBudget_nonneg (U : Names T r hr → unitary M)
    (q : M) (hMass : 0 ≤ mass q) (boundary extra : ℝ) (hB : 0 ≤ boundary) (hE : 0 ≤ extra) :
    0 ≤ fullBlockBudget T r hr U q boundary extra :=
  add_nonneg (add_nonneg (add_nonneg (div_nonneg hB hMass)
    (literalCornerBudget_nonneg T r hr U q))
    (Finset.sum_nonneg fun p _ => chainCornerBudget_nonneg T r hr U q p)) hE

/-- Explicit overall input budget. The finite number of chain patterns
is a constant for each fixed root geometry. Neither individual
coefficient probabilities nor the smallest rank fraction occur here. -/
def fullGlobalBudget (U : Names T r hr → unitary M)
    (q : Y → M) (boundary extra : Y → ℝ) : ℝ :=
  (∑ y, boundary y) +
    (1 + 5 * (Fintype.card (Chain r hr) : ℝ) ^ 2) * literalGlobalBudget T r hr U +
    (∑ y, mass (q y) * extra y)

theorem weighted_fullBlockBudget (U : Names T r hr → unitary M)
    (q : Y → M) (hq : Partition q) (hn : ∀ y, q y ≠ 0) (boundary extra : Y → ℝ) :
    (∑ y, mass (q y) * fullBlockBudget T r hr U (q y) (boundary y) (extra y)) ≤
      fullGlobalBudget T r hr U q boundary extra := by
  have hb (y : Y) : mass (q y) * (boundary y / mass (q y)) = boundary y := by
    field_simp [(partition_mass_pos hq y (hn y)).ne']
  have hl : (∑ y, mass (q y) * literalCornerBudget T r hr U (q y)) =
      literalGlobalBudget T r hr U := fiveFamily_mean_on_partition T r hr q hq hn U
  have hchain : (∑ y, mass (q y) * ∑ p : Chain r hr, chainCornerBudget T r hr U (q y) p) ≤
      5 * (Fintype.card (Chain r hr) : ℝ) ^ 2 * literalGlobalBudget T r hr U := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ p : Chain r hr,
          5 * (Fintype.card (Chain r hr) : ℝ) * literalGlobalBudget T r hr U :=
        Finset.sum_le_sum fun p _ => chain_pattern_local_budget T r hr q hq hn U p
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
  simp only [fullBlockBudget, mul_add, Finset.sum_add_distrib, hb, hl, fullGlobalBudget]
  linarith only [hchain]

/-- Finite-step sharp available detecting mass:
(1 - 8ζ)/31 - exceptionalMass. If it is positive, the same one block
satisfies the marker threshold and all cost obligations packed in the
normalized sum. The loss is division by the mass of the eligible set,
not division by the mass of the chosen block. -/
theorem select_actual_block (U : Names T r hr → unitary M) (mark : Mark T)
    (q : Y → M) (hq : Partition q) (hn : ∀ y, q y ≠ 0) (exceptional : Finset Y)
    (boundary extra : Y → ℝ) (hB : ∀ y, 0 ≤ boundary y) (hE : ∀ y, 0 ≤ extra y)
    (ζ : ℝ)
    (hW : 1 / 4 - ζ ≤ markerGlobal (value U (markerWord T r hr mark)))
    (hRoom : 0 < (1 - 8 * ζ) / 31 - WeightedCutGreedy.mass (fun y => mass (q y)) exceptional) :
    ∃ y ∉ exceptional,
      1 / 8 ≤ markerAt (q y) (value U (markerWord T r hr mark)) ∧
      fullBlockBudget T r hr U (q y) (boundary y) (extra y) ≤
        fullGlobalBudget T r hr U q boundary extra /
          ((1 - 8 * ζ) / 31 - WeightedCutGreedy.mass (fun y => mass (q y)) exceptional) := by
  classical
  let W := value U (markerWord T r hr mark)
  let μ (y : Y) := mass (q y)
  let d (y : Y) := markerAt (q y) W
  let e (y : Y) := fullBlockBudget T r hr U (q y) (boundary y) (extra y)
  have hm (y : Y) : 0 ≤ μ y := (partition_mass_pos hq y (hn y)).le
  have hed (y : Y) : 0 ≤ e y := fullBlockBudget_nonneg T r hr U _ (hm y) _ _ (hB y) (hE y)
  have hD : 1 / 4 - ζ ≤ ∑ y, μ y * d y := by
    rw [marker_decomposition q hq hn W]
    exact hW
  have hmass := DetectingComponent.weighted_detecting_nonexceptional μ d hm (partition_mass_sum hq)
    (fun y => markerAt_le_four (q y) (hn y) W) ζ hD exceptional
  obtain ⟨y, hy, he⟩ := DetectingComponent.exists_good_at_most_mean μ e hm hed
    (DetectingComponent.detecting d \ exceptional) _ hRoom hmass
  have hh := Finset.mem_sdiff.mp hy
  refine ⟨y, hh.2, (Finset.mem_filter.mp hh.1).2, he.trans ?_⟩
  exact div_le_div_of_nonneg_right (weighted_fullBlockBudget T r hr U q hq hn boundary extra) hRoom.le

end
end HaltingLCS.QuadraticSelected
