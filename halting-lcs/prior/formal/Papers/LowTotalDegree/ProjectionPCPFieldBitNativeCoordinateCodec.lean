module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeNameCodec
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMaskCodec
import Mathlib.Tactic

/-! Visible coordinate codes preserve both the exact field question and
the mask in the per-question coefficient order. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCoordinateCodec

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitNativeNameCodec
open ProjectionPCPFieldBitNativeMaskCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPShortVerifier
open BCSHalting.RecoveryPuncturedDesign

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {m ℓ q s k : ℕ} (e : F ≃ Fin q) (word : F ↪ List Bool)

local notation "Bit" => ZMod 2

def maskWire (i : Name F m ℓ s) : (Width k i → Bit) → List Bool :=
  match i with
  | .inl a => packedMask (d := allowedDegree a) (k := k) (w := auxCount a)
  | .inr _ => fun v => List.ofFn (fun j => nativeFieldBit (v j))

theorem maskWire_injective (i : Name F m ℓ s) :
    Function.Injective (maskWire (k := k) i) := by
  cases i with
  | inl a => exact packedMask_injective
  | inr b =>
    intro v w he
    funext j
    exact binaryBit.injective (congrFun (List.ofFn_injective he) j)

def coordinateWire (c : Coordinate (Width k : Name F m ℓ s → Type)) : List Bool × List Bool :=
  (nameKey e word c.1, maskWire c.1 c.2.val)

variable (C : Config F m ℓ q)

def validCoordinate (c : Coordinate (Width k : Name F m ℓ s → Type)) : Prop :=
  validName C c.1

theorem coordinateWire_injective_on :
    Set.InjOn (coordinateWire (k := k) (m := m) (ℓ := ℓ) (s := s) e word)
      {c | validCoordinate C c} := by
  intro a ha b hb he
  obtain ⟨i, v⟩ := a
  obtain ⟨j, w⟩ := b
  have hName : i = j := nameKey_injective_on e word C ha hb (congrArg Prod.fst he)
  subst j
  have hMask : v = w := Subtype.ext (maskWire_injective i (congrArg Prod.snd he))
  subst w
  rfl

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCoordinateCodec
