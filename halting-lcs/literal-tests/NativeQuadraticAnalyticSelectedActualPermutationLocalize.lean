import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualTableAcross

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Matrix Finset Filter Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCSRootWords HaltingLCSExtendTable
open HaltingGroupWitness (value)
open SlofstraSixRows HaltingLCSCornerBoundary UniformWordProjections

noncomputable section
variable {n Y : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
variable (T : Spec) (r : ℕ) (hr : 4 < r)

/-- Use positive products on both sides. Localizing a conjugation
relator first would introduce a right action on the chosen column. -/
def permutationSides (V : Names T r hr → unitary M) (σ : Permutations r)
    (p : Root r hr) (a : V1 T) : unitary M × unitary M :=
  let X := V (.binary (permTable r σ))
  let q := relabelRoot r hr σ p
  let b := firstInclude T a
  (X * V (.root p.val.1 p.val.2 p.property b),
    V (.root q.val.1 q.val.2 q.property b) * X)

def permutationDifference (V : Names T r hr → unitary M) (σ : Permutations r)
    (p : Root r hr) (a : V1 T) : M :=
  let b := permutationSides T r hr V σ p a
  (b.1 : M) - b.2

theorem permutation_raw_norm_eq (V : Names T r hr → unitary M)
    (σ : Permutations r) (p : Root r hr) (a : (firstLaw T).Seed) :
    ‖rawDefect T r hr V ⟨.perm,(σ,p),a⟩‖ =
      ‖permutationDifference T r hr V σ p ((firstLaw T).run a)‖ := by
  let v := permutationSides T r hr V σ p ((firstLaw T).run a)
  have he : value V (wordFor T r hr ⟨.perm,(σ,p),a⟩) = v.1 * v.2⁻¹ := by
    change value V (relabelWord σ p.val.1 p.val.2 p.property (firstCoeff T a)) = _
    simp only [relabelWord, value, HaltingConjugacyWords.eval, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, v, permutationSides, relabelRoot, firstCoeff,
      _root_.mul_inv_rev, mul_assoc, Bool.false_eq_true, ite_false, ite_true, firstInclude]; rfl
  unfold rawDefect permutationDifference
  rw [he, ← frobenius_mul_unitary v.2]
  change ‖(((v.1 : M) * (v.2⁻¹ : unitary M).val) - 1) * (v.2 : M)‖ =
    ‖(v.1 : M) - (v.2 : M)‖
  have hI : (v.2⁻¹ : unitary M).val * (v.2 : M) = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using congrArg Subtype.val (inv_mul_cancel v.2)
  rw [Matrix.sub_mul, one_mul, Matrix.mul_assoc, hI, Matrix.mul_one]

def permCornerBudget (V : Names T r hr → unitary M) (e : M) : ℝ :=
  𝔼 s : (Permutations r × Root r hr) × (firstLaw T).Seed,
    atCorner e (permutationDifference T r hr V s.1.1 s.1.2 ((firstLaw T).run s.2)) ‖e‖ ^ 2

theorem permCornerBudget_nonneg (V : Names T r hr → unitary M) (e : M) :
    0 ≤ permCornerBudget T r hr V e := Finset.expect_nonneg (fun _ _ => sq_nonneg _)

theorem perm_side_local_budget [Fintype Y] [Nonempty n]
    (q : Y → M) (hq : Partition q) (hn : ∀ i, q i ≠ 0) (V : Names T r hr → unitary M) :
    (∑ i, mass (q i) * permCornerBudget T r hr V (q i)) ≤
      5 * literalGlobalBudget (n := n) T r hr V := by
  let Z := (Permutations r × Root r hr) × (firstLaw T).Seed
  let d (i : Y) (s : Z) := atCorner (q i)
    (permutationDifference T r hr V s.1.1 s.1.2 ((firstLaw T).run s.2)) ‖q i‖ ^ 2
  let f (s : ActualSeed T r hr) := ‖rawDefect T r hr V s‖ ^ 2 / (Fintype.card n : ℝ)
  have he : (∑ i, mass (q i) * permCornerBudget T r hr V (q i)) =
      𝔼 s : Z, f ⟨.perm,s.1,s.2⟩ := by
    change (∑ i, mass (q i) * (𝔼 s : Z, d i s)) = _
    calc
      _ = ∑ i, (𝔼 s : Z, mass (q i) * d i s) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.mul_expect univ (d i) (mass (q i))
      _ = 𝔼 s : Z, ∑ i, mass (q i) * d i s :=
        (Finset.expect_sum_comm univ univ fun s i => mass (q i) * d i s).symm
      _ = _ := Finset.expect_congr rfl fun s _ => by
        dsimp only [d,f]
        rw [projected_corner_mass q hq hn, permutation_raw_norm_eq]
  rw [he]
  exact family_le_mean r hr (relLaw T).Seed (firstLaw T).Seed
    ((firstLaw T).Seed × (firstLaw T).Seed) (fun k s => f ⟨k,s⟩)
    (fun _ _ => by dsimp only [f]; positivity) .perm

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.permutation_raw_norm_eq
#print axioms HaltingLCS.QuadraticSelected.perm_side_local_budget
