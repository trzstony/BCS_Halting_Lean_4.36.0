module

public import Papers.LowTotalDegree.TupleNativePreparedRun
public import Papers.LowTotalDegree.TupleNativeMIPREInterpreter
import Mathlib.Tactic

/-! The cited interpreter itself can run from serialized prepared storage;
the binary execution has the same packed tapes and legacy output. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing Turing.MultiTapeTM
open MIPRE.TM.Interp

instance nativeLegacyCell_finite {Sym : Type} [Finite Sym] : Finite (NativeLegacyCell Sym) := by
  let f : NativeLegacyCell Sym → Option (Option Sym) := fun
    | .letter s => some (some s)
    | .leftBoundary => some none
    | .rightBoundary => none
  refine Finite.of_injective f ?_
  intro a b h
  cases a <;> cases b <;> simp_all [f]

abbrev NativeMIPREPrepared := NativePreparedState 13 (NativeLegacyCell Sym) Ctl

noncomputable def nativeMIPREPreparedRun (p : NativeMIPREPrepared × ℕ) : NativeMIPREPrepared :=
  nativePreparedRunClocked nativeMIPREInterpreter p

theorem nativeMIPREPreparedRun_polytime :
    ComputableInPolyTime nativeMIPREPreparedRun
      (encPair nativePreparedEncoding encUnary) nativePreparedEncoding :=
  nativePreparedRunClocked_polytime nativeMIPREInterpreter

theorem nativeMIPREPreparedRun_represents
    (inputs : Fin 7 → List Sym)
    (c : MIPRELegacyTuring.MultiInputTM.Cfg 7 6 Sym Ctl inputs)
    (p : NativeMIPREPrepared) (outputPrefix : List Sym) (t : ℕ)
    (h : NativePreparedRepresents p (nativePackedMultiCfg c outputPrefix)) :
    NativePreparedRepresents (nativeMIPREPreparedRun (p,t))
      (nativePackedMultiCfg (U.configs c t) (outputPrefix ++ U.outputString c t)) := by
  rw [← nativeMIPREInterpreter_run]
  exact nativePreparedRun_represents nativeMIPREInterpreter (fun q heads => by
    rw [nativeMIPREInterpreter, nativePackedMultiMachine, MultiTapeTM.tr_ofTr]) h t

end Papers.LowTotalDegree.Tuple
