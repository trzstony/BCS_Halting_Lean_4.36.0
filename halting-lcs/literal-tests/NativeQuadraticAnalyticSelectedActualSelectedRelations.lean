import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSecondTable
import CornerDetectingUnary

set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport
open HaltingLCSRootWords HaltingLCSCornerBoundary BaseRestrictionGap
open HaltingGroupWitness (value)

noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
variable (T : Spec) (r : ℕ) (hr : 4 < r)

abbrev relationName (a : Rel T) : Names T r hr :=
  .root (relPair r hr).val.1 (relPair r hr).val.2 (relPair r hr).property (relInclude T a).val

/-- In the relator branch the tested word really is one positive root
letter. Its normalized column error upgrades uniformly to the entire
varying relator span through the exact quarter-detecting law. -/
theorem actual_corner_relator_sq (V : Names T r hr → U n) (Q : M) (hne : Q ≠ 0)
    (hAdd : ∀ a b, V (relationName T r hr (a+b)) =
      V (relationName T r hr a) * V (relationName T r hr b)) (a : Rel T) :
    atCorner Q ((V (relationName T r hr a)).val - 1) ‖Q‖ ^ 2 ≤
      20 * literalCornerBudget T r hr V Q := by
  let X (a : Rel T) := V (relationName T r hr a)
  let _ : Fintype (Rel T) := Fintype.ofEquiv _ (relBasis T).equivFun.symm.toEquiv
  let f (s : ActualSeed T r hr) := atCorner Q (rawDefect T r hr V s) ‖Q‖ ^ 2
  have hU := relator_uniformity (relBasis T) (relLaw T).run (1/4) (by norm_num)
    (relLaw T).detects Q hne X hAdd a
  have hEq (s : (relLaw T).Seed) : f ⟨.rel,s⟩ =
      atCorner Q ((X ((relLaw T).run s)).val - 1) ‖Q‖ ^ 2 := by
    unfold f rawDefect
    change atCorner Q ((value V (relWord (i0 r hr) (i1 r hr) (h01 r hr) (relCoeff T s))).val - 1) ‖Q‖ ^ 2 = _
    simp only [relWord, letter, value, HaltingConjugacyWords.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Bool.false_eq_true, ite_false]
    rfl
  have hM := family_le_mean r hr (relLaw T).Seed (firstLaw T).Seed
    ((firstLaw T).Seed × (firstLaw T).Seed) (fun k s => f ⟨k,s⟩)
    (fun _ _ => sq_nonneg _) .rel
  change (𝔼 s : (relLaw T).Seed, f ⟨.rel,s⟩) ≤ _ at hM
  rw [show (fun s : (relLaw T).Seed => f ⟨.rel,s⟩) = _ from funext hEq] at hM
  have hk : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
  rw [hk] at hU
  change atCorner Q ((X a).val - 1) ‖Q‖ ^ 2 ≤ _
  change (𝔼 s : (relLaw T).Seed, atCorner Q ((X ((relLaw T).run s)).val - 1) ‖Q‖ ^ 2) ≤
    5 * literalCornerBudget T r hr V Q at hM
  linarith only [hU,hM]

section Varying
open SlofstraSixRows CornerBasisTransfer CornerWordTransport
variable (ω : Filter ℕ) (tiles : ℕ → Spec) (k : ℕ) (hk : 4 < k) (dim : ℕ → ℕ)
variable (Q : ∀ n, Matrix (Fin (dim n)) (Fin (dim n)) ℂ)
variable (hQ : ∀ n, (Q n).IsHermitian) (hQQ : ∀ n, Q n * Q n = Q n)
variable (hne : ∀ n, Q n ≠ 0) (B : ∀ n, CornerCoordinates (Q n))
variable (V : ∀ n, Names (tiles n) k hk → U (Fin (dim n)))
variable (P : ∀ n, Names (tiles n) k hk → CornerUnitary (Q n))
variable (ε : ℕ → ℝ) (hε : Tendsto ε ω (𝓝 0)) (hε0 : ∀ i, 0 ≤ ε i)
variable (hpol : ∀ i a, ‖(V i a).val * Q i - (P i a).val‖ / ‖Q i‖ ≤ ε i)

include hQ hQQ hne hε hε0 hpol in
theorem compressed_relator_tendsto
    (hAdd : ∀ i (a b : Rel (tiles i)), V i (relationName (tiles i) k hk (a+b)) =
      V i (relationName (tiles i) k hk a) * V i (relationName (tiles i) k hk b))
    (hL : Tendsto (fun i => literalCornerBudget (tiles i) k hk (V i) (Q i)) ω (𝓝 0))
    (a : ∀ i, Rel (tiles i)) :
    Tendsto (fun i => hsDistance
      (compressedName tiles k hk dim Q B P i (relationName (tiles i) k hk (a i))) 1) ω (𝓝 0) := by
  let z (i : ℕ) := relationName (tiles i) k hk (a i)
  have hL' : Tendsto (fun i => 20 * literalCornerBudget (tiles i) k hk (V i) (Q i)) ω (𝓝 0) := by
    simpa only [mul_zero] using hL.const_mul (20 : ℝ)
  have hA : Tendsto (fun i => atCorner (Q i) ((V i (z i)).val - 1) ‖Q i‖) ω (𝓝 0) :=
    HaltingLCSExtendUniform.tendsto_of_sq_bound (fun i => by unfold atCorner; positivity)
      (fun i => actual_corner_relator_sq (tiles i) k hk (V i) (Q i) (hne i) (hAdd i) (a i)) hL'
  have ht := name_polars_tendsto ω tiles k hk dim Q hQ hQQ hne B V P ε hε hε0 hpol
    (fun i => [z i]) (fun _ => []) 1 (by intro i; simp)
    (by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,OneMemClass.coe_one] using hA)
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,z] using ht
end Varying

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_corner_relator_sq

#print axioms HaltingLCS.QuadraticSelected.compressed_relator_tendsto
