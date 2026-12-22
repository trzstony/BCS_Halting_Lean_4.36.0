module
public import Papers.LowTotalDegree.BCSHalting.CenterWalkSmoothing
public import Papers.LowTotalDegree.BCSHalting.WeightedSmoothingPartition
import Mathlib.Tactic

/-! From vanishing actual-center smoothing slack to a sequence of
expanding labeled partitions, with vanishing exceptional mass and
total outgoing boundary. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterExpandingPartitionSequence
open Filter Matrix Finset CenterSignRounding CenterMarkovNormalized CenterWalkSmoothing
open WeightedSmoothingPartition WeightedCutGlobal WeightedCutBoundary WeightedCutGreedy
open WeightedCutHilbert WeightedCutIteration WeightedCoareaEnergy
open scoped Topology BigOperators

variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Nonempty n] [Fintype S] [Nonempty S]

omit [Nonempty n] in
theorem boundary_le_mass (A : Atoms J n) (U : S → unitary (Matrix n n ℂ)) (F : Finset J) :
    boundary (w A U) (cutBits F) ≤ mass (μ A) F := by
  calc
    boundary (w A U) (cutBits F) ≤ ∑ i, if i ∈ F then μ A i else 0 := by
      unfold boundary
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ F
      · simp only [cutBits, hi, decide_true, true_and, ite_true]
        rw [← w_rows A U i]
        exact sum_le_sum fun j _ => by split <;> first | rfl | exact w_nonneg A U i j
      · simp [cutBits, hi]
    _ = mass (μ A) F := by simp [mass]

theorem mass_le_one (A : Atoms J n) (F : Finset J) : mass (μ A) F ≤ 1 := by
  rw [← μ_sum A]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
    div_nonneg (weight_nonneg A j) (by positivity)

variable {J₀ : ℕ → Type} [∀ i, Fintype (J₀ i)] [∀ i, DecidableEq (J₀ i)]
  {dim : ℕ → ℕ} [∀ i, Nonempty (Fin (dim i))]
local notation "M" i => Matrix (Fin (dim i)) (Fin (dim i)) ℂ

theorem partition_sequence (l : Filter ℕ) (hl : Tendsto id l atTop)
    (A : ∀ i, Atoms (J₀ i) (Fin (dim i))) (U : ∀ i, S → unitary (M i))
    {κ : ℝ} (hκ : 0 < κ) (d : ℕ → ℕ) (β : ℕ → ℝ)
    (hβ : Tendsto β l (𝓝 0)) (hβ₀ : ∀ i, 0 ≤ β i)
    (hnear : ∀ i (f : J₀ i → ℝ), (∀ j, |f j| ≤ 1) →
      ‖measureVector (μ (A i)) (f - (walk (A i) (U i) ^ d i) f)‖ ≤
        ‖(Real.sqrt κ)⁻¹ • energyVector (w (A i) (U i)) f‖ + β i)
    (hsmall : ∀ i (f : J₀ i → ℝ), (∀ j, |f j| ≤ 1) →
      ‖energyVector (w (A i) (U i)) ((walk (A i) (U i) ^ d i) f)‖ ^ 2 ≤ β i ^ 2) :
    ∃ (R : ∀ i, Finset (J₀ i)) (blocks : ∀ i, List (Finset (J₀ i)))
      (label : ∀ i, J₀ i → Option (Fin (blocks i).length)),
      Tendsto (fun i => mass (μ (A i)) (R i)) l (𝓝 0) ∧
      (∀ i x, label i x = none ↔ x ∈ R i) ∧
      (∀ i x j, label i x = some j ↔ x ∈ (blocks i).get j) ∧
      (∀ i j, Expands (μ (A i)) (fun F => boundary (w (A i) (U i)) (cutBits F))
        (κ / 64) ((blocks i).get j)) ∧
      Tendsto (fun i => ∑ j,
        boundary (w (A i) (U i)) (fun x => decide (label i x = j))) l (𝓝 0) := by
  classical
  let α (i : ℕ) := 8 * Real.sqrt (β i) + 1 / (i + 1 : ℝ)
  have hα (i : ℕ) : 0 < α i := add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hα₀ : Tendsto α l (𝓝 0) := by
    have hs : Tendsto (fun i => 8 * Real.sqrt (β i)) l (𝓝 0) := by
      simpa only [Real.sqrt_zero, mul_zero] using hβ.sqrt.const_mul 8
    have hg : Tendsto (fun i : ℕ => (i + 1 : ℝ)) l atTop := by
      apply tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop.comp hl)
      simp
    have hi := tendsto_inv_atTop_zero.comp hg
    simpa only [α, Function.comp_def, ← one_div, add_zero] using hs.add hi
  have hsquare (i : ℕ) : 64 * β i ≤ α i ^ 2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * Real.sqrt (β i))
      (show 8 * Real.sqrt (β i) ≤ α i from le_add_of_nonneg_right (by positivity)) 2
    rwa [mul_pow, Real.sq_sqrt (hβ₀ i), show (8 : ℝ) ^ 2 = 64 by norm_num] at hh
  have hμ (i : ℕ) (j : J₀ i) : 0 ≤ μ (A i) j := div_nonneg (weight_nonneg (A i) j) (by positivity)
  have h := fun i => exists_partition (w (A i) (U i)) (μ (A i))
    (w_nonneg (A i) (U i)) (hμ i) (w_symm (A i) (U i)) (w_rows (A i) (U i))
    (α i) κ (β i) (hα i) hκ (hβ₀ i) (walk (A i) (U i) ^ d i)
    (fun f hf j => walk_pow_pos (A i) (U i) (d i) f hf j)
    (walk_pow_mean (A i) (U i) (d i)) (hnear i) (hsmall i)
  choose R blocks label hR hnone hsome hex hbd using h
  have hR₀ : Tendsto (fun i => mass (μ (A i)) (R i)) l (𝓝 0) := by
    have hUp : Tendsto (fun i => κ * β i * α i / 64 + 36 * β i / 64) l (𝓝 0) := by
      simpa only [mul_zero, zero_mul, zero_div, add_zero] using
        (((hβ.const_mul κ).mul hα₀).div_const 64).add ((hβ.const_mul 36).div_const 64)
    apply tendsto_const_nhds.squeeze hUp
      (fun i => sum_nonneg fun j _ => hμ i j)
    intro i
    refine (hR i).trans (add_le_add ?_ ?_)
    · apply (div_le_iff₀ (hα i)).mpr
      have hm := mul_le_mul_of_nonneg_left (hsquare i) (mul_nonneg hκ.le (hβ₀ i))
      linear_combination hm / 64
    · apply (div_le_iff₀ (sq_pos_of_pos (hα i))).mpr
      have hc : 0 ≤ 36 * β i / 64 :=
        div_nonneg (mul_nonneg (by norm_num) (hβ₀ i)) (by norm_num)
      have hm := mul_le_mul_of_nonneg_left (hsquare i) hc
      linear_combination hm
  refine ⟨R, blocks, label, hR₀, hnone, hsome, hex, ?_⟩
  have hLim := (hR₀.const_mul 2).add ((hα₀.const_mul 32).div_const 7)
  simp only [mul_zero, zero_div, add_zero] at hLim
  apply tendsto_const_nhds.squeeze hLim
  · intro i
    exact sum_nonneg fun j _ => sum_nonneg fun x _ => sum_nonneg fun y _ =>
      ite_nonneg (w_nonneg (A i) (U i) x y) le_rfl
  · intro i
    exact (hbd i).trans (add_le_add
      (mul_le_mul_of_nonneg_left (boundary_le_mass (A i) (U i) (R i)) (by norm_num))
      (mul_le_of_le_one_right (by positivity) (mass_le_one (A i) (univ \ R i))))

end Papers.LowTotalDegree.BCSHalting.CenterExpandingPartitionSequence
