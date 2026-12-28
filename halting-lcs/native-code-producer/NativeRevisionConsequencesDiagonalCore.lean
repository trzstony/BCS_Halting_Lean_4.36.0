import Mathlib.Computability.RE
import Mathlib.Tactic

set_option autoImplicit false
namespace HaltingLCS.NativeRevisionConsequencesDiagonalCore
open Nat.Partrec (Code)

theorem re_or {A : Type} [Primcodable A] {P Q : A → Prop}
    (hp : REPred P) (hq : REPred Q) : REPred (fun x => P x ∨ Q x) := by
  obtain ⟨g,hg,h⟩ := Partrec.merge' hp hq
  apply hg.dom_re.of_eq
  intro x
  simpa [Part.assert] using (h x).2

theorem selfCode {Q : Code × ℕ → Prop} (hQ : REPred Q) :
    ∃ c : Code, ∀ n : ℕ, (c.eval n).Dom ↔ Q (c,n) := by
  have hs : Partrec (fun z : Code × ℕ => Part.assert (Q z)
        fun _ => Part.some (0 : ℕ)) := by
    refine ((show Partrec _ from hQ).map (Computable.const (0 : ℕ)).to₂).of_eq ?_
    intro z
    apply Part.ext
    intro n
    simp [Part.assert]
  obtain ⟨c,hc⟩ := Code.fixed_point₂ hs.to₂
  refine ⟨c,fun n => ?_⟩
  simp [hc,Part.assert]

/-- Parameterized version of marked survival. P(x) is the originally
semidecidable input predicate and K(c,x) is the semidecidable bad marker
test. The halting completeness premise prevents marking failure on any
halting emitted input. This theorem supplies the fixed code for all x. -/
theorem uniform_no_bad {P : ℕ → Prop} {K : Code × ℕ → Prop}
    (hP : REPred P) (hK : REPred K)
    (hyes : ∀ (c : Code) (n : ℕ), (c.eval n).Dom → ¬ K (c,n)) :
    ∃ c : Code, ∀ n : ℕ, ((c.eval n).Dom ↔ P n) ∧ ¬ K (c,n) := by
  have hor : REPred (fun z : Code × ℕ => P z.2 ∨ K z) :=
    re_or (Partrec.comp hP Computable.snd) hK
  obtain ⟨c,hc⟩ := selfCode hor
  refine ⟨c,fun n => ?_⟩
  have hn : ¬ K (c,n) := fun h => hyes c n ((hc n).mpr (Or.inr h)) h
  exact ⟨(hc n).trans (or_iff_left hn),hn⟩

end HaltingLCS.NativeRevisionConsequencesDiagonalCore

#print axioms HaltingLCS.NativeRevisionConsequencesDiagonalCore.selfCode
#print axioms HaltingLCS.NativeRevisionConsequencesDiagonalCore.uniform_no_bad
