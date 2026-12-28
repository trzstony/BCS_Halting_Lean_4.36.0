import NativeRevisionGroupQuadratic

/-! Exact length-five marked-group corollary from LIN_MIP_standalone2.tex.
Use the actual quadratic presentation before the optional length-three
conversion. -/
set_option autoImplicit false
namespace HaltingLCS.NativeRevisionGroupQuadratic
open Turing.MultiTapeTM ComputableInPolyTime
open NativeRevisionGroupSplit
open NativeTableInterpreterCodec
open NativeGridFeasibility.LiteralWire (binary_unpack_rec)
open NativeHaltingLCSSpecification (halts)

theorem standalone2_marked_group_re_complete_five : ∃ α : ℚ, 0 < α ∧
    REPred Search.AcceptsRaw ∧ (∀ a, TypedYes 5 a → Search.AcceptsRaw a) ∧
    (∀ a, TypedNo 5 α a → ¬ Search.AcceptsRaw a) ∧
    ∀ P : List Bool → Prop, REPred P → ∃ f : List Bool → Wire,
      ComputableInPolyTime f encBits encWire ∧
      ∀ x, (P x → TypedYes 5 (f x)) ∧ (¬ P x → TypedNo 5 α (f x)) := by
  obtain ⟨α,hα,hDense⟩ := dense_reduction
  refine ⟨α,hα,Search.acceptsRaw_re,fun _ h => accepts_positive (typedYes_iff.mp h),
    fun _ h => rejects_negative hα.le (typedNo_iff.mp h),?_⟩
  intro P hP
  have hQ : REPred (fun n => P (unpack n)) := Partrec.comp hP binary_unpack_rec.to_comp
  obtain ⟨r,hr,hsem⟩ := NativeHaltingLCSSpecification.re_halts_poly hQ
  refine ⟨denseWire ∘ r ∘ pack,denseWire_polytime.comp (hr.comp pack_polytime),?_⟩
  intro x
  have hs : halts (r (pack x)) ↔ P x := by simpa only [unpack_pack] using hsem (pack x)
  exact ⟨fun hp => typedYes_iff.mpr ((hDense _).1 (hs.mpr hp)),
    fun hn => typedNo_iff.mpr ((hDense _).2 (fun h => hn (hs.mp h)))⟩

end HaltingLCS.NativeRevisionGroupQuadratic
#print axioms HaltingLCS.NativeRevisionGroupQuadratic.standalone2_marked_group_re_complete_five
