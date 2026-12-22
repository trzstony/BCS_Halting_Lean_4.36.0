import NativeGroupPromiseMembership
import NativeHaltingDecisionCore

set_option autoImplicit false
set_option maxHeartbeats 350000
namespace HaltingLCS.NativeGroupPromiseCode
open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets (RawInput encRaw)
open NativeHaltingLCSSpecification
open Papers.LowTotalDegree.BCSHalting

noncomputable section

theorem actual_group_problem :
    ∃ α : ℚ, 0 < α ∧ REPred Accepts ∧
      (∀ a, Yes a → Accepts a) ∧ (∀ a, No α a → ¬ Accepts a) ∧
      ∃ f : RawInput → InstanceCode,
        ComputableInPolyTime f encRaw encInstance ∧
        ∀ p, (halts p → Yes (f p)) ∧ (¬ halts p → No α (f p)) := by
  let eq := Fintype.equivFin BinaryPairedPrefix.States
  let es := Fintype.equivFin BinaryUniversalPrefix.Tape
  obtain ⟨α,hα,hp⟩ :=
    group_promise_reduction verifiedEvidence weighted_presentation_verified
  refine ⟨α,hα,accepts_re,fun _ => accepts_of_yes,fun _ => rejects_of_no hα.le,
    emittedCode eq es,emittedCode_polytime eq es,?_⟩
  intro p
  obtain ⟨hl,hm,hy,hn⟩ := hp p
  exact emitted_promises p hl hm (fun hh => quotient_of_actual p (hy hh)) hn

/-- The explicit finite-presentation promise is RE-complete. Source naturals
are in binary; each language fixes its recognizer once and for all. -/
theorem marked_group_re_complete_nat :
    ∃ α : ℚ, 0 < α ∧ REPred Accepts ∧
      (∀ a, Yes a → Accepts a) ∧ (∀ a, No α a → ¬ Accepts a) ∧
      ∀ P : ℕ → Prop, REPred P → ∃ f : ℕ → InstanceCode,
        ComputableInPolyTime f encNat encInstance ∧
        ∀ n, (P n → Yes (f n)) ∧ (¬ P n → No α (f n)) := by
  obtain ⟨α,hα,hre,hy,hn,f,hf,hp⟩ := actual_group_problem
  refine ⟨α,hα,hre,hy,hn,?_⟩
  intro P hP
  obtain ⟨r,hr,he⟩ := re_halts_poly hP
  exact ⟨f ∘ r,hf.comp hr,fun n =>
    ⟨fun h => (hp (r n)).1 ((he n).2 h), fun h => (hp (r n)).2 (h ∘ (he n).1)⟩⟩

end
end HaltingLCS.NativeGroupPromiseCode
#print axioms HaltingLCS.NativeGroupPromiseCode.actual_group_problem
#print axioms HaltingLCS.NativeGroupPromiseCode.marked_group_re_complete_nat
