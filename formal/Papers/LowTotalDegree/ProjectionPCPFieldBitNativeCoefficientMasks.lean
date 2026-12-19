module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMaskCodec
public import Papers.LowTotalDegree.ProjectionPCPFieldBitEvalNativeBridge
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeTranspose
public import Papers.LowTotalDegree.ProjectionPCPFieldBitClauses
import Mathlib.Tactic

/-! Exact short-game parity masks: the native transpose includes the
clause auxiliary zero at the end, in the original coefficient order. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCoefficientMasks

open Turing.MultiTapeTM Polynomial Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitNativePowers ProjectionPCPFieldBitNativeColumns
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitEvalNativeBridge ProjectionPCPFieldBitNativeTranspose
open ProjectionPCPFieldBitNativeMaskCodec ProjectionPCPFieldBitDual
open ProjectionPCPFieldBitCoefficients

local notation "Bit" => ZMod 2
local notation "bit" => nativeFieldBit

abbrev Input := (PowerInput × List Bool) × ℕ

def inputEncoding : Input ↪ List Bool :=
  encPair (encPair powerEncoding encBits) encUnary

def nativeCoefficientMask (p : Input) : List Bool :=
  nativeTranspose (nativeEvalColumns p.1.1, p.1.2) ++ List.replicate p.2 false

theorem nativeCoefficientMask_polytime :
    ComputableInPolyTime nativeCoefficientMask inputEncoding encBits := by
  have h₀ : ComputableInPolyTime (fun p : Input => p.1.1) inputEncoding powerEncoding := by
    unfold inputEncoding
    fun_prop
  have h₁ : ComputableInPolyTime (fun p : Input => p.1.2) inputEncoding encBits := by
    unfold inputEncoding
    fun_prop
  exact ComputableInPolyTime.bitsAppend
    (nativeTranspose_polytime.comp ((nativeEvalColumns_polytime.comp h₀).prod h₁))
    ((ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.snd _ _))

variable {k d w : ℕ} (m : Vector Bit (k + 1)) [Fact (Irreducible (Modulus m))]
variable (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = k)
variable (hk : 0 < k) (hLead : m.get (Fin.last k) = 1) (x r : Vector Bit k)

include hk hLead in
theorem nativeCoefficientMask_exact :
    nativeCoefficientMask (((((k, residueBoolWord m), residueBoolWord x), d),
      residueBoolWord r), w) =
      packedMask (transpose (binaryEval (d := d) (W := Fin w)
        (coefficientBasis m hm hd) (residueDecode m x)) r.get) := by
  let L : (Index d k (Fin w) → Bit) →ₗ[Bit] (Fin k → Bit) :=
    binaryEval (coefficientBasis m hm hd) (residueDecode m x)
  change nativeTranspose
      (nativeEvalColumns (((k, residueBoolWord m), residueBoolWord x), d), residueBoolWord r)
        ++ List.replicate w false = packedMask (transpose L r.get)
  rw [packedMask_packet, nativeEval_exact_matrix (d := d) (w := w) m hk hm hd hLead x]
  have haux (t : Fin w) : bit (transpose L r.get (.inr t)) = false := by
    change bit ((binaryEval (coefficientBasis m hm hd) (residueDecode m x)
      (unitBit (.inr t : Index d k (Fin w)))) ⬝ᵥ r.get) = _
    rw [auxiliary_column_zero m hm hd x, zero_dotProduct]
    rfl
  rw [show (fun t : Fin w => bit (transpose L r.get (.inr t))) = fun _ => false from funext haux,
    List.ofFn_const]
  apply congrArg (· ++ List.replicate w false)
  unfold nativeTranspose
  simp only [List.map_flatten, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg (List.ofFn (n := d + 1))
  funext i
  simp only [Function.comp_apply, List.map_ofFn]
  apply congrArg (List.ofFn (n := k))
  funext t
  exact maskDot_exact (L (unitBit (.inl (i, t)))) r.get

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCoefficientMasks
