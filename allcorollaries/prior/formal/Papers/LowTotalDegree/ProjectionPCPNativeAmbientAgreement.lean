module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAmbientSupport
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeNameCodec
import Mathlib.Tactic

/-! Only word representation and fixed length are needed for exact
ambient enumeration. Neither quotient arithmetic nor choice of basis
is unfolded while proving the product support identity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPNativeAmbientAgreement

open ProjectionPCPFieldBitNativeAmbient ProjectionPCPFieldBitNativeAmbientSupport
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNativeNameCodec
open Papers.LowTotalDegree.Tuple

theorem ambient_exact {F : Type} (p : ℕ × Bool) (hp : 2 < p.1)
    (enc : F ↪ List Bool) (dec : Vector (ZMod 2) (fieldBits p.1) → F)
    (hdec : ∀ a, enc (dec a) = residueBoolWord a)
    (hlen : ∀ a, (enc a).length = fieldBits p.1) (w : PointWire) :
    w ∈ ambientPoints p ↔ ∃ x : Fin (ambientDim p) → F, pointWire enc x = w := by
  constructor
  · intro hw
    obtain ⟨a, ha⟩ := ambient_repr p hp hw
    refine ⟨fun i => dec (a i), ha.symm ▸ ?_⟩
    unfold pointWire
    exact congrArg List.ofFn (funext fun i => hdec (a i))
  · rintro ⟨a, rfl⟩
    exact ambient_mem p hp _ (fun i => hlen (a i))

end Papers.LowTotalDegree.ProjectionPCPNativeAmbientAgreement
