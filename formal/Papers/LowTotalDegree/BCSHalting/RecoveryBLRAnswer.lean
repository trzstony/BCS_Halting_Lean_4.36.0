module

public import Papers.LowTotalDegree.BCSHalting.RecoveryBLRIndex

/-! Local row outcomes are repaired before extending to full punctured words. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryBLRAnswer

open RecoveryPuncturedDesign RecoveryTripleDesign RecoveryBLRIndex
open ThreeVariableVerifierCore SampledComparisonGame StrategyMatrix Cslib.Quantum
open scoped ComplexOrder

variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]

def bit (a : Bool) : ZMod 2 := if a then 1 else 0

theorem bit_parity (a : Answer) (h : parity3 a = false) :
    bit (responseAtSlot a 0) + bit (responseAtSlot a 1) = bit (responseAtSlot a 2) := by
  rcases a with ⟨u, v, w⟩
  revert h
  cases u <;> cases v <;> cases w <;> decide

open Classical in
noncomputable def word (p : OrderedPair (Fin 2) F) (a : Answer) (x : Point (Fin 2) F) :
    ZMod 2 :=
  if h : ∃ i, entry p i = x then bit (responseAtSlot (repairThreeAnswer false a) h.choose)
  else 0

omit [Fintype F] in
theorem entry_inj (p : OrderedPair (Fin 2) F) : Function.Injective (entry p) := by
  intro i j h
  apply LocalVerifierSampler.entry_injective (pairEquiv F p)
  simpa only [← entry_eq] using congrArg (indexEquiv F) h

open Classical in
omit [Fintype F] in
theorem word_at_entry (p : OrderedPair (Fin 2) F) (a : Answer) (i : Fin 3) :
    word p a (entry p i) = bit (responseAtSlot (repairThreeAnswer false a) i) := by
  have h : ∃ j, entry p j = entry p i := ⟨i, rfl⟩
  rw [word, dite_eq_left h, entry_inj p h.choose_spec]

open Classical in
omit [Fintype F] in
theorem word_even (p : OrderedPair (Fin 2) F) (a : Answer) :
    even (block p.val.1 p.val.2) (word p a) := by
  rw [even_block _ p.property]
  change word p a (entry p 0) + word p a (entry p 1) = word p a (entry p 2)
  simp only [word_at_entry]
  exact bit_parity _ (repairThreeAnswer_legal _ _)

variable {n : Type} [Fintype n] [DecidableEq n]
  [Fintype (Point (Fin 2) F → ZMod 2)] [DecidableEq (Point (Fin 2) F → ZMod 2)]

open Classical in
noncomputable def answerPOVM (p : OrderedPair (Fin 2) F) (A : POVM Answer n) :
    POVM (Point (Fin 2) F → ZMod 2) n :=
  mapOutcome (word p) A

open Classical in
omit [Fintype F] in
theorem answerPOVM_legal (p : OrderedPair (Fin 2) F) (A : POVM Answer n)
    (g : Point (Fin 2) F → ZMod 2) (h : ¬ even (block p.val.1 p.val.2) g) :
    (answerPOVM p A).effect g = 0 :=
  mapOutcome_effect_zero _ _ _ (fun a he => h (he ▸ word_even p a))

end Papers.LowTotalDegree.BCSHalting.RecoveryBLRAnswer
