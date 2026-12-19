module

public import Papers.LowTotalDegree.TupleNativeLegacyOneInput
public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import Mathlib.Tactic

/-! Actual native clock and workspace certificates for the one-input
legacy interpreter adapter. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Cslib Turing

variable {k : ℕ} {Sym State : Type}

theorem nativeLegacyMachineComputes (M : MIPRELegacyTuring.MultiTapeTM k Sym State)
    (input output : List Sym) (t : ℕ)
    (hhalt : (M.configs (M.initCfg input) t).state = none)
    (hout : M.outputString (M.initCfg input) t = output) :
    (nativeLegacyMachine M).ComputesInTimeAndSpace input output t (k * (t + 1)) := by
  let N := nativeLegacyMachine M
  let p := MultiTapeNTM.RunPath.ofDeterministic N (N.initCfg input) t
  have hr : p.last = N.runFrom (N.initCfg input) t := MultiTapeTM.runPath_last_eq_runFrom p
  have he : p.last = nativeLegacyCfg (M.configs (M.initCfg input) t) output :=
    hr.trans ((nativeLegacyRun_init M input t).trans
      (congrArg (nativeLegacyCfg (M.configs (M.initCfg input) t)) hout))
  apply MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mpr
  refine ⟨p, rfl, ?_, ?_, le_rfl, MultiTapeNTM.RunPath.space_le_mul_time_add_one p⟩
  · exact (congrArg Turing.Cfg.state he).trans hhalt
  · exact congrArg Turing.Cfg.output he

/-- Any finite-state binary one-input legacy program with a polynomial
clock supplies an actual native polynomial-time transducer certificate.
The old proof provides only its emitted word and a halting bound. -/
theorem nativeLegacyBinary_polytime {α β : Type} [Finite State]
    (M : MIPRELegacyTuring.MultiTapeTM k Bool State)
    (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (clock : ℕ → ℕ) (ht : PolynomiallyBounded clock)
    (h : ∀ a : α,
      let w := encIn a
      (M.configs (M.initCfg w) (clock w.length)).state = none ∧
        M.outputString (M.initCfg w) (clock w.length) = encOut (f a)) :
    MultiTapeTM.ComputableInPolyTime f encIn encOut := by
  apply MultiTapeTM.ComputableInTimeAndSpace.computableInPolyTime ht
    (s := fun a => k * (clock (encIn a).length + 1))
  exact ⟨k, State, inferInstance, nativeLegacyMachine M, fun a =>
    nativeLegacyMachineComputes M (encIn a) (encOut (f a)) _ (h a).1 (h a).2⟩

end Papers.LowTotalDegree.Tuple
