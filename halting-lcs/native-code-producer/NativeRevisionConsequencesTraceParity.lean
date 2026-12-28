import NativeRevisionConsequencesTraceSignedPermutation
import Mathlib.Tactic

/-! Parity observables of joint eigenmeasures are precisely products of
the underlying commuting reflections, not arbitrary spectral sums.
Tensoring the parity observations preserves signed permutations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesTraceParity
open Classical Matrix
open NativeRevisionConsequencesTraceSignedPermutation

variable {N I A : Type} [Fintype N] [Fintype A]
local notation "Mat" => Matrix N N ℂ

def character (l : List I) (b : A → I → Bool) (a : A) : ℂ :=
  ((l.map fun i => sign (b a i)).prod)

private theorem ordered_product_eigen (l : List I) (U : I → Mat)
    (E : A → Mat) (b : A → I → Bool)
    (he : ∀ a i, U i * E a = sign (b a i) • E a) (a : A) :
    (l.map U).prod * E a = character l b a • E a := by
  induction l with
  | nil => simp [character]
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons, Matrix.mul_assoc,ih,mul_smul_comm,he, character]
    simp only [smul_smul]
    rw [mul_comm]

/-- Exact product observable formula for any list of jointly diagonalized
variables. The completeness proof needs only sum-to-identity and the
concrete eigenvalue identities of the old row POVM. -/
theorem parity_product (l : List I) (U : I → Mat) (E : A → Mat) (b : A → I → Bool)
    (hE : ∑ a, E a = 1)
    (he : ∀ a i, U i * E a = sign (b a i) • E a) :
    (∑ a, character l b a • E a) = (l.map U).prod := by
  simp_rw [← ordered_product_eigen l U E b he]
  rw [← Matrix.mul_sum,hE,mul_one]

theorem parity_signed (l : List I) (U : I → Mat) (E : A → Mat) (b : A → I → Bool)
    (hE : ∑ a, E a = 1)
    (he : ∀ a i, U i * E a = sign (b a i) • E a)
    (hU : ∀ i, SignedPermutation (U i)) :
    SignedPermutation (∑ a, character l b a • E a) := by
  rw [parity_product l U E b hE he]
  exact product_signed l U hU

/-- A finite tensor observation with separable characters is exactly the
tensor of the individual observations, via the product-of-sums identity. -/
theorem tensor_observe {K : Type} [Fintype K] {B : K → Type} [∀ k, Fintype (B k)]
    (E : ∀ k, B k → Mat) (χ : ∀ k, B k → ℂ) :
    (∑ a : ∀ k, B k,
      (∏ k, χ k (a k)) • Matrix.of (fun x y : K → N => ∏ k, E k (a k) (x k) (y k))) =
      Matrix.of (fun x y : K → N => ∏ k, (∑ a : B k, χ k a • E k a) (x k) (y k)) := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

end HaltingLCS.NativeRevisionConsequencesTraceParity
#print axioms HaltingLCS.NativeRevisionConsequencesTraceParity.parity_signed
#print axioms HaltingLCS.NativeRevisionConsequencesTraceParity.tensor_observe
