module

public import MIPRE.Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import Mathlib.Tactic

/-! The cited interpreter uses an older CSLib configuration and transition
API. The current native machine carries its output in the configuration.
The adapter preserves every step, head position, work tape and output bit. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

variable {k : ℕ} {Sym State : Type} {input : List Sym}

def nativeLegacyAction (a : MIPRELegacyTuring.TransitionOut k Sym State) :
    Turing.Action k Sym State :=
  ⟨a.inputMove, a.workActions, a.outS, a.q'⟩

def nativeLegacyMachine (M : MIPRELegacyTuring.MultiTapeTM k Sym State) :
    Turing.MultiTapeTM k Sym State :=
  Turing.MultiTapeTM.ofTr M.q₀ (fun q a b => nativeLegacyAction (M.tr q a b))

def nativeLegacyCfg (c : MIPRELegacyTuring.MultiTapeTM.Cfg k Sym State input)
    (out : List Sym) : Turing.Cfg k Sym State input :=
  ⟨c.state, c.inputPos, c.workTapes, c.workTapePos, out⟩

theorem nativeLegacyInputSymbol
    (c : MIPRELegacyTuring.MultiTapeTM.Cfg k Sym State input) (out : List Sym) :
    (nativeLegacyCfg c out).inputSymbol = c.inputSymbol := rfl

theorem nativeLegacyWorkSymbols
    (c : MIPRELegacyTuring.MultiTapeTM.Cfg k Sym State input) (out : List Sym) :
    (nativeLegacyCfg c out).workTapeSymbols = c.workTapeSymbols := rfl

theorem nativeLegacyStep (M : MIPRELegacyTuring.MultiTapeTM k Sym State)
    (c : MIPRELegacyTuring.MultiTapeTM.Cfg k Sym State input) (out : List Sym) :
    (nativeLegacyMachine M).step (nativeLegacyCfg c out) =
      nativeLegacyCfg (M.step c) (out ++ (M.outputSymbol c).toList) := by
  cases hs : c.state with
  | none =>
      rw [Turing.MultiTapeTM.step_of_halt (show (nativeLegacyCfg c out).state = none from hs),
        MIPRELegacyTuring.MultiTapeTM.step_of_halt hs]
      simp only [MIPRELegacyTuring.MultiTapeTM.outputSymbol, hs, Option.toList_none,
        List.append_nil]
  | some q =>
      rw [Turing.MultiTapeTM.step_of_state (show (nativeLegacyCfg c out).state = some q from hs),
        nativeLegacyInputSymbol, nativeLegacyWorkSymbols]
      simp only [nativeLegacyMachine, Turing.MultiTapeTM.tr_ofTr,
        MIPRELegacyTuring.MultiTapeTM.step, MIPRELegacyTuring.MultiTapeTM.outputSymbol, hs]
      rfl

theorem nativeLegacyRunFrom (M : MIPRELegacyTuring.MultiTapeTM k Sym State)
    (c : MIPRELegacyTuring.MultiTapeTM.Cfg k Sym State input)
    (out : List Sym) (t : ℕ) :
    (nativeLegacyMachine M).runFrom (nativeLegacyCfg c out) t =
      nativeLegacyCfg (M.configs c t) (out ++ M.outputString c t) := by
  induction t with
  | zero =>
      rw [Turing.MultiTapeTM.runFrom, Function.iterate_zero_apply,
        MIPRELegacyTuring.MultiTapeTM.configs_zero]
      simp only [MIPRELegacyTuring.MultiTapeTM.outputString, List.range_zero,
        List.flatMap_nil, List.append_nil]
  | succ t ih =>
      rw [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply']
      change (nativeLegacyMachine M).step
        ((nativeLegacyMachine M).runFrom (nativeLegacyCfg c out) t) = _
      rw [ih, nativeLegacyStep, MIPRELegacyTuring.MultiTapeTM.outputString_succ,
        List.append_assoc]
      unfold MIPRELegacyTuring.MultiTapeTM.configs
      rw [Function.iterate_succ_apply']

theorem nativeLegacyInit (M : MIPRELegacyTuring.MultiTapeTM k Sym State) (input : List Sym) :
    (nativeLegacyMachine M).initCfg input = nativeLegacyCfg (M.initCfg input) [] :=
  rfl

/-- Exactly the old clock suffices in the current CSLib model. Output is
read from the native configuration, not an unproved list of tape events. -/
theorem nativeLegacyRun_init (M : MIPRELegacyTuring.MultiTapeTM k Sym State)
    (input : List Sym) (t : ℕ) :
    (nativeLegacyMachine M).runFrom ((nativeLegacyMachine M).initCfg input) t =
      nativeLegacyCfg (M.configs (M.initCfg input) t) (M.outputString (M.initCfg input) t) := by
  rw [nativeLegacyInit, nativeLegacyRunFrom, List.nil_append]

end Papers.LowTotalDegree.Tuple
