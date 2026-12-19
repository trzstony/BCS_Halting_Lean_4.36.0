module

public import Papers.LowTotalDegree.TupleNativeMIPREGates
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-! The ordered circuit used by the tuple verifier has exactly the original
MIPRE Boolean acceptance on every complete primary input. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open MIPRE.SAT

theorem mipreRawCompiledEval (C : Circuit) {s : ℕ} (hs : 0 < s)
    (hc : C.WellFormed) (hn : 0 < C.size) (hl : C.size ≤ s) (x : Fin C.inputs → Bool) :
    (RawClauseGate.compile (mipreRawGates C) C.inputs s hs).eval x = C.evalBits (List.ofFn x) := by
  have hlen := mipreRawGates_length C
  rw [RawClauseGate.compile_output_exact hs _ (mipreRawGates_valid C hc) (hlen.symm ▸ hn)
    (hlen.symm ▸ hl), mipreRawGates_eval, Circuit.evalBits]
  congr 1
  funext i
  by_cases hi : i < C.inputs
  · rw [dite_eq_left hi, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi)]
    exact (List.getElem_ofFn _).symm
  · rw [dite_eq_right hi, List.getD_eq_default]
    simp only [List.length_ofFn]
    omega

end Papers.LowTotalDegree.Tuple
