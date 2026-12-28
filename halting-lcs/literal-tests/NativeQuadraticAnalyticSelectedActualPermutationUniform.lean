import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualPermutationLocalize
import CornerDetectingUnary

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Matrix Finset Papers.LowTotalDegree.BCSHalting
open BaseRestrictionGap HaltingLCSCornerBoundary
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport HaltingLCSExtendTable

noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

/-- As in commutator transport but with a distinct target root. Charge
the binary table commutator only after its own boundary proof. -/
theorem permutation_conj_change (e : M) (he : e ≠ 0) (C X Y : U n) :
    |atCorner e (((C * X : U n) : M) - ((Y * C : U n) : M)) ‖e‖ -
      atCorner e (((C * X * C⁻¹ : U n) : M) - Y) ‖e‖| ≤ 2 * boundary e ‖e‖ C := by
  have hc : ((C⁻¹ : U n) : M) * (C : M) = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using congrArg Subtype.val (inv_mul_cancel C)
  have hs : (((C * X * C⁻¹ : U n) : M) - Y) * (C : M) =
      (((C * X : U n) : M) - ((Y * C : U n) : M)) := by
    simp only [Submonoid.coe_mul,Matrix.sub_mul,Matrix.mul_assoc,hc,Matrix.mul_one]
  have h := right_corner_change e (((C * X * C⁻¹ : U n) : M) - Y)
    (norm_pos_iff.mpr he) C 2 (diff_unitaries_left _ Y)
  rwa [hs] at h

theorem permutation_uniform_sq {W S : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] [Fintype S] [Nonempty S] {d : ℕ}
    (basis : Module.Basis (Fin d) (ZMod 2) W) (s : S → W)
    (e : M) (he : e ≠ 0) (C : U n) (X Y : W → U n)
    (hX : ∀ x a, X (x+a) = X x * X a) (hY : ∀ x a, Y (x+a) = Y x * Y a)
    (hdet : Detecting (1/4 : ℝ) s) (α β μ : ℝ)
    (_hα : 0 ≤ α) (_hβ : 0 ≤ β)
    (hCY : boundary e ‖e‖ C ≤ β) (hYbd : ∀ a, boundary e ‖e‖ (Y a) ≤ α)
    (hMean : (𝔼 z : S, atCorner e (((C * X (s z) : U n) : M) -
        ((Y (s z) * C : U n) : M)) ‖e‖ ^ 2) ≤ μ) (a : W) :
    atCorner e (((C * X a : U n) : M) - ((Y a * C : U n) : M)) ‖e‖ ^ 2 ≤
      16 * μ + 72 * β ^ 2 + 400 * α := by
  let f (t : W) := atCorner e (((C * X t : U n) : M) - ((Y t * C : U n) : M)) ‖e‖
  let g (t : W) := atCorner e (((C * X t * C⁻¹ : U n) : M) - Y t) ‖e‖
  have hf (t : W) : 0 ≤ f t := by unfold f atCorner; positivity
  have hg (t : W) : 0 ≤ g t := by unfold g atCorner; positivity
  have hd (t : W) : |f t - g t| ≤ 2*β :=
    (permutation_conj_change e he C (X t) (Y t)).trans (by linarith)
  have h1 (t : W) : g t ^ 2 ≤ 2*f t ^ 2 + 8*β ^ 2 := by
    have hh : g t ≤ f t + 2*β := by have h := (abs_le.mp (hd t)).1; linarith
    have hn := pow_le_pow_left₀ (hg t) hh 2
    nlinarith only [hn,sq_nonneg (f t - 2*β)]
  have h2 (t : W) : f t ^ 2 ≤ 2*g t ^ 2 + 8*β ^ 2 := by
    have hh : f t ≤ g t + 2*β := by have h := (abs_le.mp (hd t)).2; linarith
    have hn := pow_le_pow_left₀ (hf t) hh 2
    nlinarith only [hn,sq_nonneg (g t - 2*β)]
  have hm : (𝔼 z : S, g (s z) ^ 2) ≤ 2*μ + 8*β ^ 2 := by
    calc
      _ ≤ 𝔼 z : S, (2 * f (s z)^2 + 8*β^2) := expect_le_expect fun z _ => h1 (s z)
      _ = 2 * (𝔼 z : S, f (s z)^2) + 8*β^2 := by
        rw [Finset.expect_add_distrib,← Finset.mul_expect,Finset.expect_const (by simp)]
      _ ≤ _ := by linarith only [hMean]
  have hU := relabel_uniformity basis s (1/4) (by norm_num) hdet e he C X Y α hX hY hYbd a
  change g a ^ 2 ≤ (1/4 : ℝ)⁻¹ * (𝔼 z : S, g (s z) ^ 2) + (1 + (1/4 : ℝ)⁻¹) * (40 * α) at hU
  have hk : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
  rw [hk] at hU
  change f a ^ 2 ≤ _
  linarith only [h2 a,hU,hm]

variable (T : Spec) (r : ℕ) (hr : 4 < r)
variable (V : Names T r hr → U n)

theorem perm_pattern_bound (e : M) (σ : Permutations r) (p : Root r hr) :
    (𝔼 z : (firstLaw T).Seed, atCorner e
      (permutationDifference T r hr V σ p ((firstLaw T).run z)) ‖e‖ ^ 2) ≤
      (Fintype.card (Permutations r × Root r hr) : ℝ) * permCornerBudget T r hr V e := by
  let c (z : (Permutations r × Root r hr) × (firstLaw T).Seed) :=
    atCorner e (permutationDifference T r hr V z.1.1 z.1.2 ((firstLaw T).run z.2)) ‖e‖ ^ 2
  exact pattern_le_mean c (fun _ => sq_nonneg _) (σ,p)

theorem actual_permutation_uniform_sq (e : M) (he : e ≠ 0) (σ : Permutations r) (p : Root r hr)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hBin : boundary e ‖e‖ (V (.binary (permTable r σ))) ≤ β)
    (hAdd : ∀ q : Root r hr, ∀ a b : V1 T,
      V (.root q.val.1 q.val.2 q.property (firstInclude T (a+b)).val) =
        V (.root q.val.1 q.val.2 q.property (firstInclude T a).val) *
        V (.root q.val.1 q.val.2 q.property (firstInclude T b).val))
    (hRoot : ∀ q : Root r hr, ∀ a : V1 T,
      boundary e ‖e‖ (V (.root q.val.1 q.val.2 q.property (firstInclude T a).val)) ≤ α)
    (a : V1 T) :
    atCorner e (permutationDifference T r hr V σ p a) ‖e‖ ^ 2 ≤
      16 * (Fintype.card (Permutations r × Root r hr) : ℝ) * permCornerBudget T r hr V e +
        72 * β ^ 2 + 400 * α := by
  let b := firstBasis T
  let _ : Fintype (V1 T) := Fintype.ofEquiv _ b.equivFun.symm.toEquiv
  let X (q : Root r hr) (a : V1 T) := V (.root q.val.1 q.val.2 q.property (firstInclude T a).val)
  have h := permutation_uniform_sq b (firstLaw T).run e he (V (.binary (permTable r σ)))
    (X p) (X (relabelRoot r hr σ p)) (hAdd p) (hAdd (relabelRoot r hr σ p))
    (firstLaw T).detects α β _ hα hβ hBin (hRoot (relabelRoot r hr σ p))
    (perm_pattern_bound T r hr V e σ p) a
  have hh : 16 * ((Fintype.card (Permutations r × Root r hr) : ℝ) * permCornerBudget T r hr V e) =
      16 * (Fintype.card (Permutations r × Root r hr) : ℝ) * permCornerBudget T r hr V e :=
    (mul_assoc _ _ _).symm
  rwa [hh] at h

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.permutation_uniform_sq

#print axioms HaltingLCS.QuadraticSelected.actual_permutation_uniform_sq
