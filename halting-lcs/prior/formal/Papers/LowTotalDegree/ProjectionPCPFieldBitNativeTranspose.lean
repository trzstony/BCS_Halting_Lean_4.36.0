module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitDual
public import Papers.LowTotalDegree.TupleNativeBinaryConvolution
import Mathlib.Tactic

/-! Native construction of a binary transpose mask from the exact
compact basis-image packets and the right punctured coordinate. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeTranspose

open Turing.MultiTapeTM ProjectionPCPFieldBitDual

local notation "Bit" => ZMod 2
local notation "bit" => Tuple.nativeFieldBit

def maskDot (p : List Bool × List Bool) : Bool :=
  (p.1.zipWith Bool.and p.2).foldl Bool.xor false

theorem maskDot_polytime :
    ComputableInPolyTime maskDot (encPair encBits encBits) encBool := by
  exact ComputableInPolyTime.bitsFoldlWithInput Bool.xor
    (ComputableInPolyTime.bitsZipWithInput Bool.and
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)) (.const false)

private theorem bit_sum (v : List Bit) (a : Bit) :
    (v.map bit).foldl Bool.xor (bit a) = bit (a + v.sum) := by
  induction v generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.foldl_cons, ← Tuple.nativeFieldBit_add, ih, List.sum_cons,
      add_assoc]

theorem maskDot_exact {n : ℕ} (a b : Fin n → Bit) :
    maskDot (List.ofFn (bit ∘ a), List.ofFn (bit ∘ b)) = bit (a ⬝ᵥ b) := by
  have hzip : (List.ofFn (bit ∘ a)).zipWith Bool.and (List.ofFn (bit ∘ b)) =
      (List.ofFn (fun i => a i * b i)).map bit := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [Tuple.nativeFieldBit_mul]
  unfold maskDot
  rw [hzip]
  have h := bit_sum (List.ofFn (fun i => a i * b i)) 0
  simpa only [show bit 0 = false by decide, zero_add, List.sum_ofFn, dotProduct] using h

def nativeTranspose (p : List (List Bool) × List Bool) : List Bool :=
  p.1.map (fun row => maskDot (row, p.2))

theorem nativeTranspose_polytime :
    ComputableInPolyTime nativeTranspose (encPair (encList encBits) encBits) encBits := by
  apply ComputableInPolyTime.mapToBitsWithInput (enc := encBits)
  · exact ComputableInPolyTime.fst _ _
  · apply maskDot_polytime.comp
    fun_prop

theorem nativeTranspose_exact {m n : ℕ} (L : (Fin m → Bit) →ₗ[Bit] (Fin n → Bit))
    (v : Fin n → Bit) :
    nativeTranspose (List.ofFn (fun i => List.ofFn (bit ∘ L (unitBit i))), List.ofFn (bit ∘ v)) =
      List.ofFn (fun i => bit (transpose L v i)) := by
  unfold nativeTranspose
  rw [List.map_ofFn]
  congr 1
  funext i
  exact maskDot_exact (L (unitBit i)) v

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeTranspose
