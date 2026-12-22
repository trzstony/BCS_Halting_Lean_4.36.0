import NativeConcreteViewLabels
import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelNearest

/-! Changing the line parameter from the mathematical orientation to
the native first/second-point orientation keeps the actual legal binary
subspace, with the exact original degree bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeCanonicalLineLegal

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY HaltingLCSKernelSampler Tuple
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteViewLabels
open ProjectionPCPFieldBitNativeCodec
open Polynomial

noncomputable section

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k d : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

abbrev oldAxis (l : Line (K M) d) := RecoveryLineExtension.axis l

def oldOffset (l : Line (K M) d) : K M :=
  (LocalVerifierSampler.direction l (oldAxis M l))⁻¹ *
    (CanonicalVerifierLines.base (label M) l (oldAxis M l) -
      LocalVerifierSampler.base l (oldAxis M l))

def oldScale (l : Line (K M) d) : K M :=
  (LocalVerifierSampler.direction l (oldAxis M l))⁻¹ *
    CanonicalVerifierLines.step (label M) l (oldAxis M l)

theorem old_coordinate (l : Line (K M) d) (t : K M) :
    lineCoord l (canonicalLinePoint M l t) = oldOffset M l + oldScale M l * t := by
  rw [← eval_lineAxis]
  simp only [lineAxis, canonicalLinePoint_value, CanonicalVerifierLines.point,
    oldOffset, oldScale, oldAxis, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem oldScale_ne_zero (l : Line (K M) d) : oldScale M l ≠ 0 := by
  intro h
  have he : lineCoord l (canonicalLinePoint M l 0) = lineCoord l (canonicalLinePoint M l 1) := by
    rw [old_coordinate, old_coordinate, h]
    simp
  exact zero_ne_one ((canonicalLinePoint M l).injective
    ((RecoveryLineExtension.parameterEquiv l).symm.injective he))

private def affinePolynomial {F : Type} [Field F] (a b : F) : Polynomial F :=
  C a + C b * X

private theorem affine_eval {F : Type} [Field F] (a b t : F) :
    (affinePolynomial a b).eval t = a + b*t := by simp [affinePolynomial]

private theorem affine_degree {F : Type} [Field F] (a b : F) :
    (affinePolynomial a b).natDegree ≤ 1 := by
  unfold affinePolynomial
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact natDegree_mul_le.trans (by simp)

private theorem reparam_degree {F : Type} [Field F] (P : Polynomial F) (a b : F) :
    (P.comp (affinePolynomial a b)).natDegree ≤ P.natDegree := by
  refine (natDegree_comp_le).trans ?_
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left P.natDegree (affine_degree a b)

private theorem inv_affine {F : Type} [Field F] (a b t : F) (hb : b ≠ 0) :
    (-a/b) + b⁻¹*(a+b*t) = t := by
  field_simp
  ring

theorem lineLegal_exact {B : Type} (e : B → K M →ₗ[Bit] Bit) (l : Line (K M) d) (D : ℕ) :
    lineLegal (d := D) l (lineCoord l) e = lineLegal (d := D) l (canonicalLinePoint M l).symm e := by
  apply SetLike.ext
  intro w
  rw [lineLegal_iff, lineLegal_iff]
  constructor
  · rintro ⟨P, hP, hw⟩
    refine ⟨P.comp (affinePolynomial (oldOffset M l) (oldScale M l)),
      (reparam_degree P _ _).trans hP, ?_⟩
    rw [← hw]
    funext s
    obtain ⟨t, ht⟩ := (canonicalLinePoint M l).surjective s.1
    rw [eval_comp, ← ht, Equiv.symm_apply_apply, affine_eval, old_coordinate]
  · rintro ⟨P, hP, hw⟩
    refine ⟨P.comp (affinePolynomial (-(oldOffset M l) / oldScale M l) (oldScale M l)⁻¹),
      (reparam_degree P _ _).trans hP, ?_⟩
    rw [← hw]
    funext s
    obtain ⟨t, ht⟩ := (canonicalLinePoint M l).surjective s.1
    rw [eval_comp, ← ht, Equiv.symm_apply_apply, old_coordinate, affine_eval,
      inv_affine _ _ _ (oldScale_ne_zero M l)]

end

end HaltingLCS.NativeCanonicalLineLegal

#print axioms HaltingLCS.NativeCanonicalLineLegal.old_coordinate
#print axioms HaltingLCS.NativeCanonicalLineLegal.lineLegal_exact
