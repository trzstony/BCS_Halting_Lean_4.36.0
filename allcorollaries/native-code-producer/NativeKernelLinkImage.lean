import NativeKernelLineImage

/-! Exact image of the two ordered halves of the link readout. The
second half consists of repetitions of the same original input bit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeKernelLinkImage

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteViewLabels
open HaltingLCS.NativeKernelLineImage
open CVY HaltingLCSKernelSampler HaltingLCSKernelCurveCorrection Tuple
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeColumns
open ProjectionPCPFieldBitCoefficients
open Polynomial
open scoped BigOperators

noncomputable section

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k deg p : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

def readBit (hk : 0 < k) (a : Fin (deg+1) × Fin k → Bit) (t b : K M) : Bit :=
  fieldEncode (lambda M hk) b (fieldEval (basis M) t (toEncoded a))

def linkAnswer (hk : 0 < k) (nodes : Fin p → K M) (a : Fin (deg+1) × Fin k → Bit) :
    Slot (B := K M) nodes ⊕ Slot (B := K M) nodes → Bit :=
  Sum.elim (fun s => readBit M hk a s.1.val s.2) (fun _ => readBit M hk a 0 1)

theorem actualLegalLink_iff (hk : 0 < k) (nodes : Fin p → K M)
    (w : Slot (B := K M) nodes ⊕ Slot (B := K M) nodes → Bit) :
    w ∈ legalLink nodes (fieldEncode (lambda M hk)) (lambda M hk) 0 deg ↔
      ∃ a : Fin (deg+1) × Fin k → Bit, linkAnswer M hk nodes a = w := by
  rw [legalLink_iff]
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
    rcases z with s | s
    · change readBit M hk a s.1.val s.2 = _
      rw [readBit, fieldEval_eq, ha, hpoly]
      rfl
    · change readBit M hk a 0 1 = _
      rw [readBit, fieldEval_eq, ha, hpoly, fieldEncode_value, one_mul]
      rfl
  · rintro ⟨a,ha⟩
    refine ⟨polynomial (basis M) (toEncoded a), polynomial_degree _ _, ?_⟩
    rw [← ha]
    funext z
    rcases z with s | s
    · change _ = readBit M hk a s.1.val s.2
      rw [readBit, fieldEval_eq]
      rfl
    · change _ = readBit M hk a 0 1
      rw [readBit, fieldEval_eq, fieldEncode_value, one_mul]
      rfl

theorem readBit_apply (hk : 0 < k) (a : Fin (deg+1) × Fin k → Bit) (t b : K M) :
    readBit M hk a t b =
      ∑ i : Fin (deg+1), ∑ j : Fin k, a (i,j) *
        fieldEncode (lambda M hk) b (residueDecode M (basisVector j) * t^i.val) := by
  obtain ⟨l⟩ : Nonempty (Line (K M) 1) :=
    (EndToEnd.lines_nonempty (F := K M) (by decide)).to_subtype
  simpa only [readBit, lineAnswer, Equiv.symm_apply_apply] using lineAnswer_apply M hk l a t b

theorem proofHalf_apply (hk : 0 < k) (nodes : Fin p → K M) (a : Fin (deg+1) × Fin k → Bit)
    (s : Slot (B := K M) nodes) :
    linkAnswer M hk nodes a (.inl s) =
      ∑ i : Fin (deg+1), ∑ j : Fin k, a (i,j) *
        fieldEncode (lambda M hk) s.2 (residueDecode M (basisVector j) * s.1.val^i.val) :=
  readBit_apply M hk a s.1.val s.2

theorem inputHalf_apply (hk : 0 < k) (nodes : Fin p → K M) (a : Fin (deg+1) × Fin k → Bit)
    (s : Slot (B := K M) nodes) :
    linkAnswer M hk nodes a (.inr s) =
      ∑ i : Fin (deg+1), ∑ j : Fin k, a (i,j) *
        fieldEncode (lambda M hk) 1 (residueDecode M (basisVector j) * (0 : K M)^i.val) :=
  readBit_apply M hk a 0 1

end

end HaltingLCS.NativeKernelLinkImage

#print axioms HaltingLCS.NativeKernelLinkImage.actualLegalLink_iff
#print axioms HaltingLCS.NativeKernelLinkImage.proofHalf_apply
#print axioms HaltingLCS.NativeKernelLinkImage.inputHalf_apply
