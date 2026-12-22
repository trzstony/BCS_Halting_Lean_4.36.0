import NativeGroupPromiseComplete
import NativeBinaryRETransport

set_option autoImplicit false

namespace HaltingLCS.NativeGroupPromiseCode
open Turing.MultiTapeTM ComputableInPolyTime
open NativeTableInterpreterCodec (pack unpack_pack pack_polytime)
open NativeBinaryRETransport (bit_image_re)
theorem marked_group_re_complete_bits :
    ∃ α : ℚ, 0 < α ∧ REPred Accepts ∧
      (∀ a, Yes a → Accepts a) ∧ (∀ a, No α a → ¬ Accepts a) ∧
      ∀ P : List Bool → Prop, REPred P → ∃ f : List Bool → InstanceCode,
        ComputableInPolyTime f encBits encInstance ∧
        ∀ w, (P w → Yes (f w)) ∧ (¬ P w → No α (f w)) := by
  obtain ⟨α,hα,hre,hy,hn,h⟩ := marked_group_re_complete_nat
  refine ⟨α,hα,hre,hy,hn,?_⟩
  intro P hP
  obtain ⟨f,hf,hfok⟩ := h _ (bit_image_re hP)
  refine ⟨f ∘ pack, hf.comp pack_polytime, fun w => ?_⟩
  refine ⟨fun hw => (hfok (pack w)).1 ⟨w,rfl,hw⟩, fun hw => (hfok (pack w)).2 ?_⟩
  rintro ⟨x,hx,hPx⟩
  apply hw
  have he := congrArg NativeTableInterpreterCodec.unpack hx
  rw [unpack_pack,unpack_pack] at he
  exact he ▸ hPx

end HaltingLCS.NativeGroupPromiseCode
#print axioms HaltingLCS.NativeGroupPromiseCode.marked_group_re_complete_bits
