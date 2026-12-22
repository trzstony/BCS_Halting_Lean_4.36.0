import NativeCVYTestExposure
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Exact preservation of comparison outcomes under the canonical
orientation. Pulling back an ordinary Alice coefficient vector is
affine polynomial composition at the original degree; probe answers
are unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

namespace HaltingLCS.NativeCVYAnswerPullback

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteViewLabels
open HaltingLCS.NativeCVYProbeTransport HaltingLCS.NativeCVYInnerLineTransport
open HaltingLCS.NativeCVYDrawTransport HaltingLCS.NativeCVYTestExposure
open CVY ProjectionPCPFieldBitNativeCodec Polynomial Finset
open scoped BigOperators

noncomputable section

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {e k m s : ℕ} (M : Vector Bit (e+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = e)]

theorem parameterEquiv_affine (a b : K M) (ha : a ≠ 0) (l : LocalVerifierSampler.Line (K M) s) :
    ∃ A B : K M, A ≠ 0 ∧ ∀ u, parameterEquiv M a b ha l u = A*u+B := by
  let L := lineEquiv a b ha l
  let v := CanonicalVerifierLines.step (label M) L
  let x := CanonicalVerifierLines.base (label M) L
  let V := scale a (LocalVerifierSampler.direction l)
  let X := translate a b (LocalVerifierSampler.base l)
  have hv : v ≠ 0 := CanonicalVerifierLines.step_ne_zero (label M) L
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := hi
  let A : K M := V i / v i
  let B : K M := (X i - x i) / v i
  have he (u : K M) : parameterEquiv M a b ha l u = A*u+B := by
    have ht := point_transport M a b ha l u
    change x + parameterEquiv M a b ha l u • v =
      translate a b (LocalVerifierSampler.base l + u • LocalVerifierSampler.direction l) at ht
    rw [translate_line] at ht
    have ht' : x i + parameterEquiv M a b ha l u * v i = X i + u * V i :=
      congrArg (fun y : Point (K M) s => y i) ht
    have hdiv : parameterEquiv M a b ha l u = (X i + u * V i - x i) / v i := by
      apply (eq_div_iff hi).2
      linear_combination ht'
    rw [hdiv]
    dsimp only [A,B]
    field_simp [hi]
    ring
  refine ⟨A,B,?_,he⟩
  intro hA
  have hu : parameterEquiv M a b ha l 0 = parameterEquiv M a b ha l 1 := by
    rw [he, he, hA, zero_mul, zero_mul]
  exact zero_ne_one ((parameterEquiv M a b ha l).injective hu)

section PolynomialAction
variable {F : Type} [Field F]

def coeffPolynomial (p : Coefficients F s) : Polynomial F :=
  ∑ i : Fin (s+1), monomial i.val (p i)

theorem coeffPolynomial_degree (p : Coefficients F s) :
    (coeffPolynomial p).natDegree ≤ s := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (by omega)

theorem coeffPolynomial_eval (p : Coefficients F s) (t : F) :
    (coeffPolynomial p).eval t = coefficientEval s t p := by
  rw [coefficientEval_apply]
  simp only [coeffPolynomial, eval_finsetSum, eval_monomial]

def coefficientPullback (a b : F) (p : Coefficients F s) : Coefficients F s :=
  coefficientVector s ((coeffPolynomial p).comp (C b + C a * X))

theorem coefficientPullback_eval (a b : F) (p : Coefficients F s) (u : F) :
    coefficientEval s u (coefficientPullback a b p) = coefficientEval s (a*u+b) p := by
  have hlin : (C b + C a * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have hp : ((coeffPolynomial p).comp (C b + C a * X)).natDegree ≤ s :=
    natDegree_comp_le.trans ((Nat.mul_le_mul (coeffPolynomial_degree p) hlin).trans_eq (Nat.mul_one s))
  rw [coefficientPullback, coefficientEval_coefficientVector _ hp, eval_comp,
    coeffPolynomial_eval]
  simp [add_comm]

end PolynomialAction

def affineCoefficients (a b : K M) (ha : a ≠ 0) (l : LocalVerifierSampler.Line (K M) s) :
    K M × K M := let h := parameterEquiv_affine M a b ha l; (h.choose,h.choose_spec.choose)

theorem affineCoefficients_apply (a b : K M) (ha : a ≠ 0) (l : LocalVerifierSampler.Line (K M) s)
    (u : K M) :
    parameterEquiv M a b ha l u =
      (affineCoefficients M a b ha l).1*u + (affineCoefficients M a b ha l).2 :=
  (parameterEquiv_affine M a b ha l).choose_spec.choose_spec.2 u

def pullbackAnswer (R : Reparam (K M) k m) (q : AliceQuestion (K M) k m s)
    (p : Coefficients (K M) s) : Coefficients (K M) s :=
  match q with
  | .inl (j,l) =>
    let ab := affineCoefficients M (R.a j) (R.b j) (R.nonzero j) l
    coefficientPullback ab.1 ab.2 p
  | .inr _ => p

theorem ordinaryAnswer_eval (R : Reparam (K M) k m) (j : OuterQuestion (K M) k m)
    (l : LocalVerifierSampler.Line (K M) s) (p : Coefficients (K M) s) (u : K M) :
    coefficientEval s u (pullbackAnswer M R (.inl (j,l)) p) =
      coefficientEval s (parameterEquiv M (R.a j) (R.b j) (R.nonzero j) l u) p := by
  unfold pullbackAnswer
  rw [coefficientPullback_eval, affineCoefficients_apply M]

theorem accepts_transport (locations : Fin k → Point (K M) m) (lambda : K M → Bit)
    (alice : AliceQuestion (K M) k m s → Coefficients (K M) s)
    (bobField : BobFieldQuestion (K M) k m s → K M) (bobBit : Fin k → Bit)
    (d : BitDraw (K M) k m s) :
    bitAccepts lambda (fun q => pullbackAnswer M (actualReparam M) q (alice (reparamAlice M (actualReparam M) q)))
      (bobField ∘ reparamBobField M (actualReparam M)) bobBit (testForDraw locations d) ↔
    bitAccepts lambda alice bobField bobBit (nativeTest M locations (reparamDraw M (actualReparam M) d)) := by
  rw [nativeTest_commutes]
  rcases d with ⟨j,l,u⟩ | ⟨⟨j,t,z⟩,o⟩
  · simp only [testForDraw, bitAccepts, reparamTest, Function.comp_apply]
    rw [ordinaryAnswer_eval]
  · rcases o with _ | u
    · rcases j with l | ⟨i,v⟩
      · rfl
      · by_cases h : t = 0 <;> simp [testForDraw, h, bitAccepts, reparamTest, pullbackAnswer]
    · rfl

end

end HaltingLCS.NativeCVYAnswerPullback

#print axioms HaltingLCS.NativeCVYAnswerPullback.parameterEquiv_affine
#print axioms HaltingLCS.NativeCVYAnswerPullback.coefficientPullback_eval
#print axioms HaltingLCS.NativeCVYAnswerPullback.accepts_transport
