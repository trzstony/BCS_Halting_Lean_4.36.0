import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualProductSide
import NativeQuadraticAnalyticSelectedActualSelectedBlock

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Matrix Finset Papers.LowTotalDegree.BCSHalting
open HaltingLCSCornerBoundary BaseRestrictionGap HaltingLCS.DetectingSupport
open HaltingLCS.LiteralTests HaltingLCSRootWords
open HaltingGroupWitness (value)
open MatrixGroupWords

noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
variable (T : Spec) (r : ℕ) (hr : 4 < r)
variable (V : Names T r hr → U n)

def namedRoot (p : Root r hr) (a : V2 T) : U n :=
  V (.root p.val.1 p.val.2 p.property a.val)

theorem actual_comm_sample_sq (e : M) (he : e ≠ 0) (β : ℝ) (hβ : 0 ≤ β)
    (hRoot : ∀ (p : Root r hr) (a : V2 T), boundary e ‖e‖ (namedRoot T r hr V p a) ≤ β) (p : Compat r hr)
    (a b : (firstLaw T).Seed × (firstLaw T).Seed) :
    cornerComm e (namedRoot T r hr V p.val.1 (secondLaw T a))
      (namedRoot T r hr V p.val.2 (secondLaw T b)) ^ 2 ≤
        2 * atCorner e (rawDefect T r hr V ⟨.comm,p,a,b⟩) ‖e‖ ^ 2 + 32 * β^2 := by
  let X := namedRoot T r hr V p.val.1 (secondLaw T a)
  let Y := namedRoot T r hr V p.val.2 (secondLaw T b)
  have h := product_word_side_sq e he X Y 1 β hβ (hRoot _ _) (hRoot _ _)
  have hw : value V (wordFor T r hr ⟨.comm,p,a,b⟩) = localComm X Y := by
    change value V (wordComm (relWord p.val.1.val.1 p.val.1.val.2 p.val.1.property (secondCoeff T a))
      (relWord p.val.2.val.1 p.val.2.val.2 p.val.2.property (secondCoeff T b))) = _
    rw [value_wordComm]
    simp [relWord,letter,value,HaltingConjugacyWords.eval,localComm,X,Y,namedRoot,secondCoeff,NativeQuadraticAnalytic.coeff₂]
  simpa only [cornerMult,cornerComm,one_mul, OneMemClass.coe_one, ← hw, rawDefect] using h


theorem comm_pattern_corner_bound (e : M) (p : Compat r hr) :
    (𝔼 a : (firstLaw T).Seed × (firstLaw T).Seed,
      𝔼 b : (firstLaw T).Seed × (firstLaw T).Seed,
        atCorner e (rawDefect T r hr V ⟨.comm,p,a,b⟩) ‖e‖ ^ 2) ≤
      5 * (Fintype.card (Compat r hr) : ℝ) * literalCornerBudget T r hr V e := by
  let S := (firstLaw T).Seed × (firstLaw T).Seed
  let d : Compat r hr × (S × S) → ℝ :=
    fun z => atCorner e (rawDefect T r hr V ⟨.comm,z.1,z.2.1,z.2.2⟩) ‖e‖ ^ 2
  have hp := pattern_le_mean d (fun _ => sq_nonneg _) p
  rw [← Finset.univ_product_univ,Finset.expect_product] at hp
  have hm := family_le_mean r hr (relLaw T).Seed (firstLaw T).Seed S
    (fun k s => atCorner e (rawDefect T r hr V ⟨k,s⟩) ‖e‖ ^ 2)
    (fun _ _ => sq_nonneg _) .comm
  exact hp.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by
    unfold literalCornerBudget literalMean testMean
    ring))

theorem actual_comm_sample_mean (e : M) (he : e ≠ 0) (β : ℝ) (hβ : 0 ≤ β)
    (hRoot : ∀ (p : Root r hr) (a : V2 T), boundary e ‖e‖ (namedRoot T r hr V p a) ≤ β) (p : Compat r hr) :
    (𝔼 a : (firstLaw T).Seed × (firstLaw T).Seed,
      𝔼 b : (firstLaw T).Seed × (firstLaw T).Seed,
        cornerComm e (namedRoot T r hr V p.val.1 (secondLaw T a))
          (namedRoot T r hr V p.val.2 (secondLaw T b)) ^ 2) ≤
      10 * (Fintype.card (Compat r hr) : ℝ) * literalCornerBudget T r hr V e + 32*β^2 := by
  have h := comm_pattern_corner_bound T r hr V e p
  let S := (firstLaw T).Seed × (firstLaw T).Seed
  let d (a b : S) := atCorner e (rawDefect T r hr V ⟨.comm,p,a,b⟩) ‖e‖ ^ 2
  have hs : (𝔼 a : S, 𝔼 b : S, (2*d a b + 32*β^2)) =
      2 * (𝔼 a : S, 𝔼 b : S, d a b) + 32*β^2 := by
    simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
  have hb := Finset.expect_le_expect (s := (Finset.univ : Finset S)) fun a _ =>
    Finset.expect_le_expect (s := (Finset.univ : Finset S)) fun b _ =>
      actual_comm_sample_sq T r hr V e he β hβ hRoot p a b
  change _ ≤ (𝔼 a : S, 𝔼 b : S, (2*d a b + 32*β^2)) at hb
  rw [hs] at hb
  change (𝔼 a : S, 𝔼 b : S, d a b) ≤ _ at h
  linarith only [hb,h]

theorem actual_mult_sample_sq (e : M) (he : e ≠ 0) (β : ℝ) (hβ : 0 ≤ β)
    (hRoot : ∀ (p : Root r hr) (a : V2 T), boundary e ‖e‖ (namedRoot T r hr V p a) ≤ β) (p : Chain r hr) (a b : (firstLaw T).Seed) :
    cornerMult e (namedRoot T r hr V (chainLeft r hr p) (firstInclude T ((firstLaw T).run a)))
      (namedRoot T r hr V (chainRight r hr p) (firstInclude T ((firstLaw T).run b)))
      (namedRoot T r hr V (chainOut r hr p) (secondLaw T (a,b))) ^ 2 ≤
      2 * atCorner e (chainDifference T r hr V p a b) ‖e‖ ^ 2 + 32*β^2 := by
  exact product_word_side_sq e he _ _ _ β hβ (hRoot _ _) (hRoot _ _)

theorem actual_mult_sample_mean (e : M) (he : e ≠ 0) (β : ℝ) (hβ : 0 ≤ β)
    (hRoot : ∀ (p : Root r hr) (a : V2 T), boundary e ‖e‖ (namedRoot T r hr V p a) ≤ β) (p : Chain r hr) :
    (𝔼 a : (firstLaw T).Seed, 𝔼 b : (firstLaw T).Seed,
      cornerMult e (namedRoot T r hr V (chainLeft r hr p) (firstInclude T ((firstLaw T).run a)))
        (namedRoot T r hr V (chainRight r hr p) (firstInclude T ((firstLaw T).run b)))
        (namedRoot T r hr V (chainOut r hr p) (secondLaw T (a,b))) ^ 2) ≤
      2 * chainCornerBudget T r hr V e p + 32*β^2 := by
  let S := (firstLaw T).Seed
  let d (a b : S) := atCorner e (chainDifference T r hr V p a b) ‖e‖ ^ 2
  have hs : (𝔼 a : S, 𝔼 b : S, (2*d a b + 32*β^2)) =
      2 * (𝔼 a : S, 𝔼 b : S, d a b) + 32*β^2 := by
    simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
  have hb := Finset.expect_le_expect (s := (Finset.univ : Finset S)) fun a _ =>
    Finset.expect_le_expect (s := (Finset.univ : Finset S)) fun b _ =>
      actual_mult_sample_sq T r hr V e he β hβ hRoot p a b
  change _ ≤ (𝔼 a : S, 𝔼 b : S, (2*d a b + 32*β^2)) at hb
  rw [hs] at hb
  exact hb.trans_eq (by unfold chainCornerBudget; rw [← Finset.univ_product_univ, Finset.expect_product])

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_comm_sample_mean
#print axioms HaltingLCS.QuadraticSelected.actual_mult_sample_sq

#print axioms HaltingLCS.QuadraticSelected.actual_mult_sample_mean
