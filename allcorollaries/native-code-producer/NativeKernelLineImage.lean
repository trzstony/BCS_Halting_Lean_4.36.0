import NativeConcreteKernel
import NativeConcreteViewLabels
import NativeCanonicalLineLegal
import Papers.LowTotalDegree.ProjectionPCPFieldBitCoefficients
import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeColumns

/-! The columns computed by the native line readout act on exactly the
legal line words, by field evaluation in the real residue basis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

namespace HaltingLCS.NativeKernelLineImage

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteViewLabels
open HaltingLCS.NativeCanonicalLineLegal
open CVY HaltingLCSKernelSampler Tuple
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeColumns
open ProjectionPCPFieldBitCoefficients
open Polynomial Finset
open scoped BigOperators

noncomputable section

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k d : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

def basis : K M ≃ₗ[Bit] (Fin k → Bit) :=
  coefficientBasis M (Fact.out) (Fact.out)

def toEncoded (a : Fin (d+1) × Fin k → Bit) : Index d k Empty → Bit :=
  Sum.elim a Empty.elim

def lineAnswer (hk : 0 < k) (l : Line (K M) d) {deg : ℕ}
    (a : Fin (deg+1) × Fin k → Bit) (s : l.val × K M) : Bit :=
  fieldEncode (lambda M hk) s.2
    (fieldEval (basis M) ((canonicalLinePoint M l).symm s.1) (toEncoded a))

theorem actualLegal_iff (hk : 0 < k) (l : Line (K M) d) (deg : ℕ)
    (w : l.val × K M → Bit) :
    w ∈ lineLegal (d := deg) l (lineCoord l) (fieldEncode (lambda M hk)) ↔
      ∃ a : Fin (deg+1) × Fin k → Bit, lineAnswer M hk l a = w := by
  rw [lineLegal_exact M, lineLegal_iff]
  constructor
  · rintro ⟨P,hP,hw⟩
    let a : Fin (deg+1) × Fin k → Bit := fun i => basis M (P.coeff i.1.val) i.2
    refine ⟨a, ?_⟩
    have ha : toEncoded a = encodePolynomial (d := deg) (basis M) P Empty.elim := by
      funext i
      rcases i with i | e
      · rfl
      · exact e.elim
    have hpoly := polynomial_encode (basis M) P (Empty.elim : Empty → Bit) hP
    rw [← hw]
    funext z
    rw [lineAnswer, fieldEval_eq, ha, hpoly]
  · rintro ⟨a,ha⟩
    refine ⟨polynomial (basis M) (toEncoded a), polynomial_degree _ _, ?_⟩
    rw [← ha]
    funext z
    rw [lineAnswer, fieldEval_eq]

private theorem basisVector_value (i j : Fin k) :
    (basisVector i).get j = if j = i then 1 else 0 := by
  change (Vector.ofFn (fun r : Fin k => if r = i then (1 : Bit) else 0))[j.val] = _
  exact Vector.getElem_ofFn j.isLt

private theorem expand_coeff (a : Fin (d+1) × Fin k → Bit) (i : Fin (d+1)) :
    coeff (basis M) (toEncoded a) i = ∑ j : Fin k, a (i,j) • residueDecode M (basisVector j) := by
  have hs : (fun r => a (i,r)) = ∑ j : Fin k, a (i,j) • (basisVector j).get := by
    funext r
    rw [Finset.sum_apply]
    simp [Pi.smul_apply, smul_eq_mul, basisVector_value, mul_ite]
  change (basis M).symm (fun r => a (i,r)) = _
  rw [hs, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact congrArg (a (i,j) • ·)
    (coefficientBasis_symm_apply M (Fact.out) (Fact.out) (basisVector j))

/-- The exact binary matrix entry formula used by the native row acts
linearly on the complete polynomial coefficient vector. -/
theorem lineAnswer_apply (hk : 0 < k) (l : Line (K M) d) {deg : ℕ}
    (a : Fin (deg+1) × Fin k → Bit) (t b : K M) :
    lineAnswer M hk l a (canonicalLinePoint M l t,b) =
      ∑ i : Fin (deg+1), ∑ j : Fin k, a (i,j) *
        fieldEncode (lambda M hk) b (residueDecode M (basisVector j) * t^i.val) := by
  unfold lineAnswer
  simp only [Equiv.symm_apply_apply]
  change fieldEncode (lambda M hk) b
    (∑ i : Fin (deg+1), coeff (basis M) (toEncoded a) i * t^i.val) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [expand_coeff M a i, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (a (i,j) • residueDecode M (basisVector j)) * t^i.val =
      a (i,j) • (residueDecode M (basisVector j) * t^i.val) := by
    simp only [Algebra.smul_def, mul_assoc]
  rw [he, map_smul]
  rfl

end

end HaltingLCS.NativeKernelLineImage

#print axioms HaltingLCS.NativeKernelLineImage.actualLegal_iff
#print axioms HaltingLCS.NativeKernelLineImage.lineAnswer_apply
