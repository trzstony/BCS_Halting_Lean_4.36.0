import NativeQuadraticPublicWire
import NativeCodeScopedTags

/-! Numeric naming of the joint alphabet. Public labels use the same
name as the five families; proof-only generators are additionally
tagged with the root pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000
namespace HaltingLCS.NativeQuadraticRowRegistry

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.LiteralTests (Root)
open HaltingLCS.NativeRootRegistry (pairCode pairCode_injective)
open HaltingLCS.NativeCodeScopedTags (Raw Name)

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} (D : PairRegistry (A T) r hr)
variable (encode : ∀ q : Root r hr, CodeGen D q ↪ Raw)

def scopedWire : JointName D → Name
  | .inl p => .inl (publicWire D p)
  | .inr ⟨q,s⟩ => .inr (pairCode q,encode q s.val)

theorem scopedWire_injective : Function.Injective (scopedWire D encode) := by
  intro a b h
  rcases a with a | ⟨q,s⟩ <;> rcases b with b | ⟨p,t⟩
  · exact congrArg Sum.inl (publicWire_injective D (Sum.inl.inj h))
  · cases h
  · cases h
  · have he : (pairCode q,encode q s.val) = (pairCode p,encode p t.val) := Sum.inr.inj h
    have hq : q = p := pairCode_injective (congrArg (fun a : (ℕ × ℕ) × Raw => a.1) he)
    subst p
    have hs : s = t := Subtype.ext ((encode q).injective
      (congrArg (fun a : (ℕ × ℕ) × Raw => a.2) he))
    cases hs
    rfl

def scopedWireEmbedding : JointName D ↪ Name :=
  ⟨scopedWire D encode,scopedWire_injective D encode⟩

end
end HaltingLCS.NativeQuadraticRowRegistry

#print axioms HaltingLCS.NativeQuadraticRowRegistry.scopedWireEmbedding
