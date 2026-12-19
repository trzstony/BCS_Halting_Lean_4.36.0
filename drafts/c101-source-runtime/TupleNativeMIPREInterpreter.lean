module

public import Papers.LowTotalDegree.TupleNativeLegacyPackInputs
public import MIPRE.TM.Interp.Machine
import Mathlib.Tactic

/-! The actual pinned MIPRE interpreter, running on prepared native work
tapes with an exact output trail. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing

def nativeMIPREInterpreter :
    MultiTapeTM 13 (NativeLegacyCell MIPRE.TM.Interp.Sym) MIPRE.TM.Interp.Ctl :=
  nativePackedMultiMachine MIPRE.TM.Interp.U

/-- Each of the cited interpreter's steps is a native step. The seven
bounded read-only input heads are represented on native work tapes,
with all six original work tapes, controls and output preserved. -/
theorem nativeMIPREInterpreter_run
    (inputs : Fin 7 → List MIPRE.TM.Interp.Sym)
    (c : MIPRELegacyTuring.MultiInputTM.Cfg 7 6 MIPRE.TM.Interp.Sym MIPRE.TM.Interp.Ctl inputs)
    (outputPrefix : List MIPRE.TM.Interp.Sym) (t : ℕ) :
    nativeMIPREInterpreter.runFrom (nativePackedMultiCfg c outputPrefix) t =
      nativePackedMultiCfg (MIPRE.TM.Interp.U.configs c t)
        (outputPrefix ++ MIPRE.TM.Interp.U.outputString c t) :=
  nativePackedMultiRunFrom MIPRE.TM.Interp.U c outputPrefix t

end Papers.LowTotalDegree.Tuple
