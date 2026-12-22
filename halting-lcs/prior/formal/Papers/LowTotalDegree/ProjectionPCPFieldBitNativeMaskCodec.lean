module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldLabel
import Mathlib.Tactic

/-! Literal coefficient-basis mask order: degree first, then field digit,
then the optional clause witness coordinate. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMaskCodec

open Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitCoefficients ProjectionPCPFieldBitNativeFieldLabel

local notation "Bit" => ZMod 2
local notation "bit" => nativeFieldBit

def indexOrder (d k w : ℕ) : Index d k (Fin w) ≃ Fin ((d + 1) * k + w) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin w))).trans finSumFinEquiv

theorem indexOrder_inl {d k w : ℕ} (i : Fin (d + 1)) (r : Fin k) :
    (indexOrder d k w (.inl (i, r))).val = i.val * k + r.val := by
  simp [indexOrder, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

theorem indexOrder_inr {d k w : ℕ} (r : Fin w) :
    (indexOrder d k w (.inr r)).val = (d + 1) * k + r.val := by
  simp [indexOrder, Nat.add_comm]

def packedMask {d k w : ℕ} (v : Index d k (Fin w) → Bit) : List Bool :=
  List.ofFn (fun i => bit (v ((indexOrder d k w).symm i)))

theorem packedMask_injective {d k w : ℕ} :
    Function.Injective (packedMask (d := d) (k := k) (w := w)) := by
  intro a b h
  have hp := List.ofFn_injective h
  funext j
  have hJ := congrFun hp (indexOrder d k w j)
  simp only [Equiv.symm_apply_apply] at hJ
  exact binaryBit.injective hJ

theorem packedMask_packet {d k w : ℕ} (v : Index d k (Fin w) → Bit) :
    packedMask v =
      (List.ofFn (fun i : Fin (d + 1) =>
        List.ofFn (fun r : Fin k => bit (v (.inl (i, r)))))).flatten
          ++ List.ofFn (fun j : Fin w => bit (v (.inr j))) := by
  unfold packedMask
  rw [List.ofFn_add, List.ofFn_mul]
  congr 1
  · apply congrArg List.flatten
    apply congrArg (List.ofFn (n := d + 1))
    funext i
    apply congrArg (List.ofFn (n := k))
    funext r
    apply congrArg (fun t => bit (v t))
    exact (Equiv.symm_apply_eq (indexOrder d k w)).mpr (Fin.ext (indexOrder_inl i r).symm)
  · apply congrArg (List.ofFn (n := w))
    funext r
    apply congrArg (fun t => bit (v t))
    exact (Equiv.symm_apply_eq (indexOrder d k w)).mpr (Fin.ext (indexOrder_inr r).symm)

theorem packedMask_length {d k w : ℕ} (v : Index d k (Fin w) → Bit) :
    (packedMask v).length = (d + 1) * k + w := by simp [packedMask]

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMaskCodec
