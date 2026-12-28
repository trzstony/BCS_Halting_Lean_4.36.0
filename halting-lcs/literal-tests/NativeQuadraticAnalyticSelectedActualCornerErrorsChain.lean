import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualCornerErrors

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests

open Matrix Finset
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport
open HaltingLCSCornerBoundary BaseRestrictionGap
open HaltingLCSRootWords MatrixGroupWords SlofstraSixRows
open HaltingGroupWitness (value)
open UniformWordProjections

noncomputable section

variable {n Y : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

variable (T : Spec) (r : ℕ) (hr : 4 < r)

def chainSides (U : Names T r hr → unitary M)
    (p : Chain r hr) (x y : (firstLaw T).Seed) : unitary M × unitary M :=
  let X := U (.root p.val.1 p.val.2.1 p.property.1 (firstCoeff T x))
  let Y := U (.root p.val.2.1 p.val.2.2 p.property.2.1 (firstCoeff T y))
  (X * Y * X⁻¹ * Y⁻¹, U (.root p.val.1 p.val.2.2 p.property.2.2 (firstCoeff T x * firstCoeff T y)))

def chainDifference (U : Names T r hr → unitary M)
    (p : Chain r hr) (x y : (firstLaw T).Seed) : M :=
  ((chainSides T r hr U p x y).1 : M) - ((chainSides T r hr U p x y).2 : M)

theorem chain_raw_norm_eq (U : Names T r hr → unitary M)
    (p : Chain r hr) (x y : (firstLaw T).Seed) :
    ‖rawDefect T r hr U ⟨.mul, p, x, y⟩‖ = ‖chainDifference T r hr U p x y‖ := by
  let UV := chainSides T r hr U p x y
  have hv : value U (wordFor T r hr ⟨.mul, p, x, y⟩) = UV.1 * UV.2⁻¹ := by
    change value U (chainWord p.val.1 p.val.2.1 p.val.2.2
      p.property.1 p.property.2.1 p.property.2.2 (firstCoeff T x) (firstCoeff T y)) = _
    rw [chainWord, HaltingGroupWitness.value_append, value_wordComm]
    simp [relWord, letter, UV, chainSides, HaltingGroupWitness.value]
  unfold rawDefect chainDifference
  rw [hv, ← frobenius_mul_unitary UV.2]
  change ‖(((UV.1 : M) * (UV.2⁻¹ : unitary M).val) - 1) * (UV.2 : M)‖ =
    ‖(UV.1 : M) - (UV.2 : M)‖
  have hi : (UV.2⁻¹ : unitary M).val * (UV.2 : M) = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
      congrArg Subtype.val (inv_mul_cancel UV.2)
  rw [Matrix.sub_mul, one_mul, Matrix.mul_assoc, hi, Matrix.mul_one]

/-- In the product branch it is the two sides' difference, rather than
the relator minus one in the small corner, that is localized. Their
global norms agree by right unitarity, so this exact identity has no
circular assumption that the resulting degree-four entry preserves
the chosen corner. -/
theorem chain_side_localization [Nonempty n] [Fintype Y]
    (q : Y → M) (hq : Partition q) (hn : ∀ i, q i ≠ 0)
    (U : Names T r hr → unitary M) (p : Chain r hr)
    (x y : (firstLaw T).Seed) :
    (∑ i, mass (q i) * atCorner (q i) (chainDifference T r hr U p x y) ‖q i‖ ^ 2) =
      ‖rawDefect T r hr U ⟨.mul, p, x, y⟩‖ ^ 2 / (Fintype.card n : ℝ) := by
  rw [projected_corner_mass q hq hn, chain_raw_norm_eq]

/-- The whole rank-weighted budget of any fixed actual chain pattern is
controlled by the literal global mean. The only multiplier is the
number of index patterns times five; coefficient probabilities remain
inside the exact prescribed product expectation. -/
theorem chain_pattern_local_budget [Nonempty n] [Fintype Y]
    (q : Y → M) (hq : Partition q) (hn : ∀ i, q i ≠ 0)
    (U : Names T r hr → unitary M) (p : Chain r hr) :
    (∑ i, mass (q i) * (𝔼 z : (firstLaw T).Seed × (firstLaw T).Seed,
      atCorner (q i) (chainDifference T r hr U p z.1 z.2) ‖q i‖ ^ 2)) ≤
      5 * (Fintype.card (Chain r hr) : ℝ) *
        literalMean T r hr (fun s => ‖rawDefect T r hr U s‖ ^ 2 / (Fintype.card n : ℝ)) := by
  let c (s : ActualSeed T r hr) := ‖rawDefect T r hr U s‖ ^ 2 / (Fintype.card n : ℝ)
  have hc (s : ActualSeed T r hr) : 0 ≤ c s := by dsimp only [c]; positivity
  have he : (∑ i, mass (q i) * (𝔼 z : (firstLaw T).Seed × (firstLaw T).Seed,
      atCorner (q i) (chainDifference T r hr U p z.1 z.2) ‖q i‖ ^ 2)) =
      𝔼 z : (firstLaw T).Seed × (firstLaw T).Seed, c ⟨.mul, p, z.1, z.2⟩ := by
    let Z := (firstLaw T).Seed × (firstLaw T).Seed
    let f (i : Y) (z : Z) := atCorner (q i) (chainDifference T r hr U p z.1 z.2) ‖q i‖ ^ 2
    change (∑ i, mass (q i) * (𝔼 z : Z, f i z)) = _
    calc
      _ = ∑ i, (𝔼 z : Z, (mass (q i) * f i z)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.mul_expect univ (f i) (mass (q i))
      _ = 𝔼 z : Z, ∑ i, mass (q i) * f i z :=
        (Finset.expect_sum_comm univ univ fun z i => mass (q i) * f i z).symm
      _ = _ := Finset.expect_congr rfl fun z _ =>
        chain_side_localization T r hr q hq hn U p z.1 z.2
  rw [he]
  have h₁ := pattern_le_mean (fun z : Chain r hr × ((firstLaw T).Seed × (firstLaw T).Seed) =>
    c ⟨.mul,z.1,z.2.1,z.2.2⟩) (fun z => hc _) p
  have h₂ := family_le_mean r hr (relLaw T).Seed (firstLaw T).Seed
    ((firstLaw T).Seed × (firstLaw T).Seed) (fun f a => c ⟨f,a⟩) (fun f a => hc _) .mul
  change (𝔼 z : Chain r hr × ((firstLaw T).Seed × (firstLaw T).Seed),
    c ⟨.mul,z.1,z.2.1,z.2.2⟩) ≤ 5 * literalMean T r hr c at h₂
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by ring))

end
end HaltingLCS.QuadraticSelected
