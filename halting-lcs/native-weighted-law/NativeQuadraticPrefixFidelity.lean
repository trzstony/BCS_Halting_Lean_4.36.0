import NativeQuadraticDenseCorrect
import NativeQuadraticPrefixEncoding
import RelatorFidelity

set_option maxHeartbeats 1800000

/-! Exact serialization of the new quadratic relation family on the packed
tile palette, followed by the actual bounded coefficient evaluator. -/
namespace HaltingLCS.NativeQuadraticPrefix
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeQuadratic
open HaltingLCS.NativeQuadraticDense (encodeExpr)
open HaltingLCS.RelatorFidelity

open HaltingLCS.NativeQuadraticDense in
theorem denseOutput_exact (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    let out := denseOutput (T.length, emit (pack T mark))
    out.1 = width T.length ∧ out.2.1.map (value T.length) =
      (NativeQuadratic.relators T).map HaltingLCS.DetectingSupport.wordEval ∧
      value T.length out.2.2 = HaltingLCS.DetectingSupport.wordEval
        (markerExpr ((List.finRange T.length).filter (fun i => decide (i ∈ mark)))) := by
  rw [emit_agree]
  refine ⟨rfl, ?_,evalRow_exact _ ((marker_degree _).trans (by decide))⟩
  simp only [denseOutput,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p hp
  exact evalRow_exact p (relators_degree T p hp)

#print axioms denseOutput_exact
end HaltingLCS.NativeQuadraticPrefix
