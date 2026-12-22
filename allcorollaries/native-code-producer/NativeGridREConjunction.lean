import Mathlib.Computability.RE

set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility

theorem re_and_bool {α : Type} [Primcodable α]
    {f : α → Bool} (hf : Computable f) {p : α → Prop} (hp : REPred p) :
    REPred (fun a => f a = true ∧ p a) := by
  unfold REPred at hp ⊢
  refine (Partrec.cond hf hp Partrec.none).of_eq fun a => ?_
  apply Part.ext
  intro u
  cases u
  cases h : f a <;> simp [h]

end HaltingLCS.NativeGridFeasibility

#print axioms HaltingLCS.NativeGridFeasibility.re_and_bool
