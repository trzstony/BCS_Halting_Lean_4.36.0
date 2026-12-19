module

public import Papers.LowTotalDegree.TupleNativeLegacyMachine
public import MIPRE.TM.MultiInput.OneInputEquiv
import Mathlib.Tactic

/-! Operate the cited source's arity-one machine in the current CSLib API.
Unlike the old equivalence of records, this includes the actual transition
and emitted-output correspondence. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open MIPRELegacyTuring

variable {k : ℕ} {Sym State : Type} {input : List Sym}

abbrev LegacyOneCfg (k : ℕ) (Sym State : Type) (input : List Sym) :=
  MIPRELegacyTuring.MultiInputTM.Cfg 1 k Sym State (fun _ => input)

def legacyOneOldCfg (c : LegacyOneCfg k Sym State input) :
    MIPRELegacyTuring.MultiTapeTM.Cfg k Sym State input :=
  (MIPRELegacyTuring.MultiInputTM.cfgEquiv input).symm c

private theorem legacyOne_read (c : LegacyOneCfg k Sym State input) :
    (fun _ : Fin 1 => (legacyOneOldCfg c).inputSymbol) = c.inputSymbols := by
  funext j
  rw [Fin.fin_one_eq_zero j]
  rfl

theorem legacyOneStep (M : MIPRELegacyTuring.MultiInputTM 1 k Sym State)
    (c : LegacyOneCfg k Sym State input) :
    M.toCSLib.step (legacyOneOldCfg c) = legacyOneOldCfg (M.step c) := by
  have hw : (legacyOneOldCfg c).workTapeSymbols = c.workTapeSymbols := rfl
  cases hs : c.state with
  | none =>
      rw [MIPRELegacyTuring.MultiTapeTM.step_of_halt
        (show (legacyOneOldCfg c).state = none from hs),
        MIPRELegacyTuring.MultiInputTM.step_of_halt hs]
  | some q =>
      unfold MIPRELegacyTuring.MultiTapeTM.step MIPRELegacyTuring.MultiInputTM.step
      rw [show (legacyOneOldCfg c).state = some q from hs, hs]
      simp only [MIPRELegacyTuring.MultiInputTM.toCSLib, legacyOne_read, hw]
      rfl

theorem legacyOneOutput (M : MIPRELegacyTuring.MultiInputTM 1 k Sym State)
    (c : LegacyOneCfg k Sym State input) :
    M.toCSLib.outputSymbol (legacyOneOldCfg c) = M.outputSymbol c := by
  have hw : (legacyOneOldCfg c).workTapeSymbols = c.workTapeSymbols := rfl
  cases hs : c.state with
  | none =>
      unfold MIPRELegacyTuring.MultiTapeTM.outputSymbol MIPRELegacyTuring.MultiInputTM.outputSymbol
      rw [show (legacyOneOldCfg c).state = none from hs, hs]
  | some q =>
      unfold MIPRELegacyTuring.MultiTapeTM.outputSymbol MIPRELegacyTuring.MultiInputTM.outputSymbol
      rw [show (legacyOneOldCfg c).state = some q from hs, hs]
      simp only [MIPRELegacyTuring.MultiInputTM.toCSLib, legacyOne_read, hw]

def nativeLegacyOneMachine (M : MIPRELegacyTuring.MultiInputTM 1 k Sym State) :
    Turing.MultiTapeTM k Sym State :=
  nativeLegacyMachine M.toCSLib

def nativeLegacyOneCfg (c : LegacyOneCfg k Sym State input) (out : List Sym) :
    Turing.Cfg k Sym State input :=
  nativeLegacyCfg (legacyOneOldCfg c) out

theorem nativeLegacyOneStep (M : MIPRELegacyTuring.MultiInputTM 1 k Sym State)
    (c : LegacyOneCfg k Sym State input) (out : List Sym) :
    (nativeLegacyOneMachine M).step (nativeLegacyOneCfg c out) =
      nativeLegacyOneCfg (M.step c) (out ++ (M.outputSymbol c).toList) := by
  unfold nativeLegacyOneMachine nativeLegacyOneCfg
  rw [nativeLegacyStep, legacyOneStep, legacyOneOutput]

theorem nativeLegacyOneRunFrom (M : MIPRELegacyTuring.MultiInputTM 1 k Sym State)
    (c : LegacyOneCfg k Sym State input) (out : List Sym) (t : ℕ) :
    (nativeLegacyOneMachine M).runFrom (nativeLegacyOneCfg c out) t =
      nativeLegacyOneCfg (M.configs c t) (out ++ M.outputString c t) := by
  induction t with
  | zero =>
      rw [Turing.MultiTapeTM.runFrom, Function.iterate_zero_apply,
        MIPRELegacyTuring.MultiInputTM.configs_zero]
      simp only [MIPRELegacyTuring.MultiInputTM.outputString, List.range_zero,
        List.flatMap_nil, List.append_nil]
  | succ t ih =>
      rw [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply']
      change (nativeLegacyOneMachine M).step
        ((nativeLegacyOneMachine M).runFrom (nativeLegacyOneCfg c out) t) = _
      rw [ih, nativeLegacyOneStep, MIPRELegacyTuring.MultiInputTM.outputString_succ,
        List.append_assoc]
      unfold MIPRELegacyTuring.MultiInputTM.configs
      rw [Function.iterate_succ_apply']

end Papers.LowTotalDegree.Tuple
