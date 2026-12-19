module

public import Papers.LowTotalDegree.TupleNativeLegacyInputTape
import Mathlib.Tactic

/-! Run a legacy multi-input machine with its read-only inputs preloaded
onto native work tapes. The native machine never uses its ordinary input
head during this phase. Boundary markers make the input-head clamps exact. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing

variable {i w : ℕ} {Sym State : Type} {inputs : Fin i → List Sym}

def nativePackedMultiMachine (M : MIPRELegacyTuring.MultiInputTM i w Sym State) :
    MultiTapeTM (i + w) (NativeLegacyCell Sym) State :=
  MultiTapeTM.ofTr M.q₀ fun q _ read =>
    let a := M.tr q (fun j => nativeLegacyReadCell (read (Fin.castAdd w j)))
      (fun j => nativeLegacyReadCell (read (Fin.natAdd i j)))
    { inputTape := .zero
      workTapes := Fin.addCases
        (fun j => (none, nativeLegacyClampMove (read (Fin.castAdd w j)) (a.inputMoves j)))
        (fun j => ((a.workActions j).1.map (Option.map NativeLegacyCell.letter),
          (a.workActions j).2))
      output := a.outS.map NativeLegacyCell.letter
      state := a.q' }

def nativePackedMultiCfg (c : MIPRELegacyTuring.MultiInputTM.Cfg i w Sym State inputs)
    (out : List Sym) : Turing.Cfg (i + w) (NativeLegacyCell Sym) State [] where
  state := c.state
  inputPos := 1
  workTapes := Fin.addCases (fun j => nativeLegacyInputTape (inputs j))
    (fun j z => (c.workTapes j z).map NativeLegacyCell.letter)
  workTapePos := Fin.addCases (fun j => (c.inputPos j).val) c.workTapePos
  output := out.map NativeLegacyCell.letter

private theorem nativePackedMultiCfg_readInput
    (c : MIPRELegacyTuring.MultiInputTM.Cfg i w Sym State inputs) (out : List Sym) (j : Fin i) :
    (nativePackedMultiCfg c out).workTapeSymbols (Fin.castAdd w j) =
      nativeLegacyInputTape (inputs j) (c.inputPos j).val := by
  simp only [Turing.Cfg.workTapeSymbols, nativePackedMultiCfg, Fin.addCases_left]

private theorem nativePackedMultiCfg_decodeInput
    (c : MIPRELegacyTuring.MultiInputTM.Cfg i w Sym State inputs) (out : List Sym) :
    (fun j => nativeLegacyReadCell ((nativePackedMultiCfg c out).workTapeSymbols
      (Fin.castAdd w j))) = c.inputSymbols := by
  funext j
  rw [nativePackedMultiCfg_readInput]
  exact nativeLegacyInputTape_read c j

private theorem nativePackedMultiCfg_decodeWork
    (c : MIPRELegacyTuring.MultiInputTM.Cfg i w Sym State inputs) (out : List Sym) :
    (fun j => nativeLegacyReadCell ((nativePackedMultiCfg c out).workTapeSymbols
      (Fin.natAdd i j))) = c.workTapeSymbols := by
  funext j
  simp only [Turing.Cfg.workTapeSymbols, nativePackedMultiCfg, Fin.addCases_right,
    MIPRELegacyTuring.MultiInputTM.Cfg.workTapeSymbols]
  cases c.workTapes j (c.workTapePos j) <;> rfl

private theorem nativePackedMultiAction (M : MIPRELegacyTuring.MultiInputTM i w Sym State)
    (c : MIPRELegacyTuring.MultiInputTM.Cfg i w Sym State inputs)
    (out : List Sym) (q : State) :
    let pc := nativePackedMultiCfg c out
    let a := M.tr q c.inputSymbols c.workTapeSymbols
    (nativePackedMultiMachine M).tr q pc.inputSymbol pc.workTapeSymbols =
      { inputTape := .zero
        workTapes := Fin.addCases
          (fun j => (none, nativeLegacyClampMove (nativeLegacyInputTape (inputs j)
            (c.inputPos j).val) (a.inputMoves j)))
          (fun j => ((a.workActions j).1.map (Option.map NativeLegacyCell.letter),
            (a.workActions j).2))
        output := a.outS.map NativeLegacyCell.letter
        state := a.q' } := by
  dsimp only
  rw [nativePackedMultiMachine, MultiTapeTM.tr_ofTr]
  rw [nativePackedMultiCfg_decodeInput, nativePackedMultiCfg_decodeWork]
  simp only [nativePackedMultiCfg_readInput]

private theorem nativePackedIndexCases (j : Fin (i + w)) :
    (∃ k : Fin i, j = Fin.castAdd w k) ∨ (∃ k : Fin w, j = Fin.natAdd i k) :=
  Fin.addCases (fun k => Or.inl ⟨k, rfl⟩) (fun k => Or.inr ⟨k, rfl⟩) j

/-- The native packed machine exactly simulates a legacy transition from a
prepared configuration, including its output and all head positions. -/
theorem nativePackedMultiStep (M : MIPRELegacyTuring.MultiInputTM i w Sym State)
    (c : MIPRELegacyTuring.MultiInputTM.Cfg i w Sym State inputs) (out : List Sym) :
    (nativePackedMultiMachine M).step (nativePackedMultiCfg c out) =
      nativePackedMultiCfg (M.step c) (out ++ (M.outputSymbol c).toList) := by
  cases hs : c.state with
  | none =>
      rw [MultiTapeTM.step_of_halt (show (nativePackedMultiCfg c out).state = none from hs),
        MIPRELegacyTuring.MultiInputTM.step_of_halt hs]
      simp only [MIPRELegacyTuring.MultiInputTM.outputSymbol, hs, Option.toList_none,
        List.append_nil]
  | some q =>
      rw [MultiTapeTM.step_of_state (show (nativePackedMultiCfg c out).state = some q from hs),
        nativePackedMultiAction]
      simp only [MIPRELegacyTuring.MultiInputTM.step,
        MIPRELegacyTuring.MultiInputTM.outputSymbol, hs]
      let a := M.tr q c.inputSymbols c.workTapeSymbols
      apply Turing.Cfg.ext
      · rfl
      · change moveInputPos (1 : Fin 2) .zero = 1
        exact moveInputPos_zero _
      · funext j z
        obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := nativePackedIndexCases j
        · simp only [Action.apply_workTapes, Fin.addCases_left, nativePackedMultiCfg]
        · simp only [Action.apply_workTapes, Fin.addCases_right, nativePackedMultiCfg]
          cases hv : ((M.tr q c.inputSymbols c.workTapeSymbols).workActions j).1 with
          | none => simp
          | some v =>
              by_cases hz : z = c.workTapePos j <;> simp [hz, Function.update]
      · funext j
        obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := nativePackedIndexCases j
        · simp only [Action.apply_workTapePos, Fin.addCases_left, nativePackedMultiCfg]
          exact (nativeLegacyInputTape_move (inputs j) (c.inputPos j) (a.inputMoves j)).symm
        · simp only [Action.apply_workTapePos, Fin.addCases_right, nativePackedMultiCfg]
      · simp only [Action.apply_output, nativePackedMultiCfg, List.map_append,
          ← Option.toList_map]

theorem nativePackedMultiRunFrom (M : MIPRELegacyTuring.MultiInputTM i w Sym State)
    (c : MIPRELegacyTuring.MultiInputTM.Cfg i w Sym State inputs)
    (out : List Sym) (t : ℕ) :
    (nativePackedMultiMachine M).runFrom (nativePackedMultiCfg c out) t =
      nativePackedMultiCfg (M.configs c t) (out ++ M.outputString c t) := by
  induction t with
  | zero =>
      rw [MultiTapeTM.runFrom, Function.iterate_zero_apply,
        MIPRELegacyTuring.MultiInputTM.configs_zero]
      simp only [MIPRELegacyTuring.MultiInputTM.outputString, List.range_zero,
        List.flatMap_nil, List.append_nil]
  | succ t ih =>
      rw [MultiTapeTM.runFrom, Function.iterate_succ_apply']
      change (nativePackedMultiMachine M).step
        ((nativePackedMultiMachine M).runFrom (nativePackedMultiCfg c out) t) = _
      rw [ih, nativePackedMultiStep, MIPRELegacyTuring.MultiInputTM.outputString_succ,
        List.append_assoc]
      unfold MIPRELegacyTuring.MultiInputTM.configs
      rw [Function.iterate_succ_apply']

end Papers.LowTotalDegree.Tuple
