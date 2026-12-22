module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec
public import Papers.LowTotalDegree.TupleNativeBinaryEnumeration
public import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Tactic

/-! Uniform field labels for the library's exact canonical line names.
The typed enumeration uses the same native power-basis word at each digit. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldLabel

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple ProjectionPCPFieldBitNativeCodec

local notation "Bit" => ZMod 2

def binaryBit : Bit ≃ Bool where
  toFun := nativeFieldBit
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

def fieldLabel {k : ℕ} (m : Vector Bit (k + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = k) : AdjoinRoot (Modulus m) ≃ Fin (2 ^ k) :=
  (coefficientBasis m hm hd).toEquiv.trans
    ((Equiv.piCongrRight (fun _ : Fin k => binaryBit)).trans (Cslib.BitString.equivFin k))

def residueEncode {k : ℕ} (m : Vector Bit (k + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = k) (x : AdjoinRoot (Modulus m)) : Vector Bit k :=
  Vector.ofFn (coefficientBasis m hm hd x)

theorem residueEncode_get {k : ℕ} (m : Vector Bit (k + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = k) (x : AdjoinRoot (Modulus m)) (i : Fin k) :
    (residueEncode m hm hd x).get i = coefficientBasis m hm hd x i :=
  Vector.getElem_ofFn i.isLt

theorem residueDecode_encode {k : ℕ} (m : Vector Bit (k + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = k) (x : AdjoinRoot (Modulus m)) :
    residueDecode m (residueEncode m hm hd x) = x := by
  apply (coefficientBasis m hm hd).injective
  rw [coefficientBasis_decode]
  funext i
  exact residueEncode_get m hm hd x i

theorem residueEncode_decode {k : ℕ} (m : Vector Bit (k + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = k) (v : Vector Bit k) :
    residueEncode m hm hd (residueDecode m v) = v := by
  apply Vector.ext
  intro j hj
  change (residueEncode m hm hd (residueDecode m v)).get ⟨j, hj⟩ = v.get ⟨j, hj⟩
  rw [residueEncode_get, coefficientBasis_decode]

theorem fieldLabel_exact {k : ℕ} (m : Vector Bit (k + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = k) (x : AdjoinRoot (Modulus m)) :
    ofBits (residueBoolWord (residueEncode m hm hd x)) = (fieldLabel m hm hd x).val := by
  change ofBits (List.ofFn (fun i => nativeFieldBit ((residueEncode m hm hd x).get i))) = _
  simp only [residueEncode_get]
  change (List.ofFn (fun i => nativeFieldBit (coefficientBasis m hm hd x i))).foldr Nat.bit 0 =
    (Cslib.BitString.equivFin k (fun i => nativeFieldBit (coefficientBasis m hm hd x i))).val
  rw [← Cslib.BitString.lsbValue_eq_foldr_bit, Cslib.BitString.lsbValue_ofFn]

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldLabel
