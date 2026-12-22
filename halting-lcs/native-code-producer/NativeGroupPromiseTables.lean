import NativeGroupPromiseComplete
import NativeExplicitTableHalting

set_option autoImplicit false

namespace HaltingLCS.NativeGroupPromiseCode
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal ComputableInPolyTime
open NativeTableSerializationPrimrec (eDesc)
open NativeExplicitTableHalting (rawTable rawTable_polytime rawTable_halts)

theorem marked_group_for_explicit_tables :
    ∃ α : ℚ, 0 < α ∧ ∃ f : Desc × List Bool → InstanceCode,
      ComputableInPolyTime f (encPair eDesc encBits) encInstance ∧
      ∀ p, ((p.1.eval (p.2.map Bool.toNat)).Dom → Yes (f p)) ∧
        (¬ (p.1.eval (p.2.map Bool.toNat)).Dom → No α (f p)) := by
  obtain ⟨α,hα,_,_,_,f,hf,hp⟩ := actual_group_problem
  refine ⟨α,hα,f ∘ rawTable,hf.comp rawTable_polytime,?_⟩
  intro p
  simpa only [Function.comp_apply, rawTable_halts] using hp (rawTable p)

end HaltingLCS.NativeGroupPromiseCode
#print axioms HaltingLCS.NativeGroupPromiseCode.marked_group_for_explicit_tables
