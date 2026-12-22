module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendUniform
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-! Realize the exact Section 4 table group, and its permutation subgroup,
from the vanishing finite-stage squared errors. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendTable

open Filter Topology SlofstraSixRows BaseRestrictionGap
open HaltingLCSExtendSplits HaltingLCSExtendTraceGerm HaltingLCSExtendUniform

abbrev Table (r : ℕ) := Matrix.SpecialLinearGroup (Fin r) (ZMod 2)
abbrev Permutations (r : ℕ) := Equiv.Perm (Fin r)

/-- The inverse in `permMatrixHom` is the convention needed for the
matrix acting on columns to send the basis vector i to σ(i). -/
def permTable (r : ℕ) : Permutations r →* Table r where
  toFun σ := ⟨Matrix.permMatrixHom σ, by
    change Matrix.det (σ⁻¹.permMatrix (ZMod 2)) = 1
    rw [Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ⁻¹) with h | h
    · simp [h]
    · rw [h]
      decide⟩
  map_one' := Subtype.ext (map_one Matrix.permMatrixHom)
  map_mul' σ τ := Subtype.ext (map_mul Matrix.permMatrixHom σ τ)

def indexPerm (r : ℕ) : Permutations r →* Equiv.Perm (Index r) where
  toFun σ := Equiv.Perm.sumCongr σ 1
  map_one' := Equiv.Perm.sumCongr_one
  map_mul' σ τ := by rw [Equiv.Perm.sumCongr_mul, mul_one]

theorem indexPerm_block {r : ℕ} (σ : Permutations r) (i : Index r) :
    blockRank (indexPerm r σ i) = blockRank i := by
  rcases i with i | (i | ⟨⟩) <;> rfl

theorem indexPerm_allowed {r : ℕ} (hr : 4 < r) (σ : Permutations r) {i j : Index r}
    (h : (manuscriptGeometry r hr).Allowed i j) :
    (manuscriptGeometry r hr).Allowed (indexPerm r σ i) (indexPerm r σ j) := by
  refine ⟨(indexPerm r σ).injective.ne h.1, ?_⟩
  change blockRank (indexPerm r σ i) ≤ blockRank (indexPerm r σ j)
  rw [indexPerm_block, indexPerm_block]
  exact h.2

variable {ι : Type} {ω : Filter ι} {dim : ι → ℕ} {D E : ι → Type}
  [∀ n, AddCommGroup (D n)] [∀ n, Module (ZMod 2) (D n)]
  [∀ n, AddCommGroup (E n)] [∀ n, Module (ZMod 2) (E n)]

/-- From the two tested squared defects; the table at (1,1) already
forces the identity class. The permutation action fixes the other blocks. -/
def tableOfUniformSq {r : ℕ} {hr : 4 < r}
    (A : ApproxRoots ω dim D E (manuscriptGeometry r hr))
    (U₀ : Table r → TracialUnitaryQuotient.Seqs dim) (εt εp : ι → ℝ)
    (hεt : Tendsto εt ω (𝓝 0)) (hεp : Tendsto εp ω (𝓝 0))
    (hT : ∀ n g h, hsDistance (U₀ (g * h) n) (U₀ g n * U₀ h n) ^ 2 ≤ εt n)
    (hP : ∀ n (σ : Permutations r) i j (a : D n), (manuscriptGeometry r hr).Allowed i j →
      hsDistance
        (U₀ (permTable r σ) n * (A.T n i j (A.includeD n a)).toMul * (U₀ (permTable r σ) n)⁻¹)
        (A.T n (indexPerm r σ i) (indexPerm r σ j) (A.includeD n a)).toMul ^ 2 ≤ εp n) :
    ApproxIndexTable A (Table r) (Permutations r) where
  permEmbed := permTable r
  σ := indexPerm r
  allowed σ _ _ := indexPerm_allowed hr σ
  U := U₀
  one_defect := tendsto_of_sq_bound (fun _ => TracialUnitaryQuotient.distance_nonneg _ _) (by
    intro n
    have he := hsDistance_left (U₀ 1 n) 1 (U₀ 1 n)
    rw [mul_one, hsDistance_symm 1 (U₀ 1 n)] at he
    simpa only [one_mul, he] using hT n 1 1) hεt
  mul_defect g h := tendsto_of_sq_bound (fun _ => TracialUnitaryQuotient.distance_nonneg _ _)
    (fun n => hT n g h) hεt
  conj_defect σ i j a hij :=
    tendsto_of_sq_bound (fun _ => TracialUnitaryQuotient.distance_nonneg _ _)
      (fun n => hP n σ i j (a n) hij) hεp

end Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendTable
