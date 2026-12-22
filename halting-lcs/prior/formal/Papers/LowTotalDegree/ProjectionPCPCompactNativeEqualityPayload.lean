module

public import Papers.LowTotalDegree.ProjectionPCPShortNativeCaseAgreement
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeQuestionExact
import Mathlib.Tactic

/-! The native equality row uses the exact transpose of the field
evaluation map in the question-specific ordered coefficient coordinates. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactNativeEqualityPayload

open Cslib.Logic.PL Polynomial Papers.LowTotalDegree.Tuple
open ProjectionPCPCompactCNF ProjectionPCPCompactGame ProjectionPCPCompactNativeModel
open ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNativeModulus
open ProjectionPCPFieldBitNativeQuestionExact ProjectionPCPFieldBitNativeQuestionWire
open ProjectionPCPFieldBitNativeDrawCodec ProjectionPCPFieldBitNativeNameCodec
open ProjectionPCPFieldBitNativeCoordinateCodec ProjectionPCPShortNativeConstraintLoops
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeCurvePackets ProjectionPCPFieldBitNativeCoefficientMasks
open ProjectionPCPFieldBitNativeMaskCodec ProjectionPCPFieldBitCoefficients
open ProjectionPCPFieldBitDual ProjectionPCPShortVerifier ProjectionPCPFieldBitNativeFieldOrder
open ProjectionPCPShortNativeBranchExact ProjectionPCPShortNativeVisibleCodec
open ProjectionPCPShortNativeRowCodec ProjectionPCPShortNativeRead
open BCSHalting.RecoveryPuncturedDesign

local notation "Bit" => ZMod 2

section Generic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
  {m ℓ q s k : ℕ} (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : ProjectionPCPFieldSampler.Config F m ℓ q)
  (key : Name F m ℓ s → ProjectionPCPNativeTicketTable.Key)
  (r : Draw F m ℓ s) (p : Point (Width k (right C r)) Bit)

theorem equalityShape :
    rowWire (code key) (.tested (equalityConstraint basis C r p)) =
      (2, .inl true, [(key (left C r), maskWire (left C r) (drawTranspose basis C r p).val),
        (key (right C r), maskWire (right C r) p.val)]) := rfl

theorem transposeShape :
    maskWire (left C r) (drawTranspose basis C r p).val =
      packedMask (transpose
        (binaryEval (d := allowedDegree (questions C r).1)
          (W := Fin (auxCount (questions C r).1)) basis (evalAt C r)) p.val) := rfl

end Generic

variable {k d a : ℕ} (v : Vector Bit (k + 1))
  (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = k)
  [Fact (Irreducible (Modulus v))]

theorem coefficientPacket_exact (hk : 0 < k) (hLead : v.get (Fin.last k) = 1)
    (x : AdjoinRoot (Modulus v)) (p : Fin k → Bit) :
    nativeCoefficientMask (((((k, residueBoolWord v), encodedFieldWord v hm hd x), d),
      residueBoolWord (Vector.ofFn p)), a) =
      packedMask (transpose (binaryEval (d := d) (W := Fin a)
        (coefficientBasis v hm hd) x) p) := by
  have h := nativeCoefficientMask_exact v hm hd hk hLead (d := d) (w := a)
    (residueEncode v hm hd x) (Vector.ofFn p)
  rw [residueDecode_encode] at h
  have hp : (Vector.ofFn p).get = p := by
    funext i
    exact Vector.getElem_ofFn i.isLt
  rw [hp] at h
  rw [encodedWord_eq]
  exact h

end Papers.LowTotalDegree.ProjectionPCPCompactNativeEqualityPayload
