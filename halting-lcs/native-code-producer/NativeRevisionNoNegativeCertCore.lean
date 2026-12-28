import Mathlib.Computability.Halting

/-! The exact computability obstruction behind the manuscript's
limitation on upper-bound certificates. It does not require the
reducer to be injective or the certificate predicate to be decidable. -/
set_option autoImplicit false
namespace HaltingLCS.NativeRevisionNoNegativeCertCore

open Nat.Partrec (Code)

theorem no_complete_negative_certificates {A : Type} [Primcodable A]
    (R : Code × ℕ → A) (hR : Computable R)
    (C : A → Prop) (hC : REPred C)
    (sound : ∀ c n, (c.eval n).Dom → ¬ C (R (c,n)))
    (complete : ∀ c n, ¬ (c.eval n).Dom → C (R (c,n))) : False := by
  have hzero : REPred (fun c : Code => C (R (c,0))) :=
    Partrec.comp hC (hR.comp (Computable.id.pair (Computable.const 0)))
  apply ComputablePred.halting_problem_not_re 0
  exact hzero.of_eq fun c => ⟨fun h y => sound c 0 y h, complete c 0⟩

end HaltingLCS.NativeRevisionNoNegativeCertCore

#print axioms HaltingLCS.NativeRevisionNoNegativeCertCore.no_complete_negative_certificates
