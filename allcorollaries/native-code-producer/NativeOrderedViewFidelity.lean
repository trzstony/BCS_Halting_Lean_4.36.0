import NativeLegalViewPackets
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewModel

/-! Common interface for the branch-specific geometry and answer-space
proofs. It explicitly pairs every occurrence and every readout slot,
rather than identifying views by their sets of visible labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 470000
namespace HaltingLCS.NativeOrderedViewFidelity

open HaltingLCS.NativeLegalViewPackets
open HaltingLCS.NativeBinarySelection (rowSpace)
open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView

noncomputable section

variable {N : ℕ} {R : Type} [Fintype R] (V : Views N R)

structure Witness (r : R) (v : CoefficientView) where
  size_eq : v.2.2.1.length = V.width r
  exactIndex : ∀ j : Fin v.2.2.1.length,
    v.2.2.1.get j = (V.index r (Fin.cast size_eq j)).val
  exactRange :
    rowSpace v.2.2.1.length (computeView v).2.2.2.1 =
      (V.legal r).comap (LinearMap.pi fun i : Fin (V.width r) =>
        LinearMap.proj (Fin.cast size_eq.symm i))

theorem index_bound {r : R} {v : CoefficientView} (w : Witness V r v) (i : ℕ)
    (hi : i ∈ v.2.2.1) : i < N := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
  rw [w.exactIndex j]
  exact (V.index r (Fin.cast w.size_eq j)).isLt

theorem honest_row {r : R} {v : CoefficientView} (w : Witness V r v)
    (x : Word N) (hx : restrict V r x ∈ V.legal r) :
    (fun j : Fin v.2.2.1.length =>
      x ⟨v.2.2.1.get j,index_bound V w _ (List.get_mem ..)⟩) ∈
      rowSpace v.2.2.1.length (computeView v).2.2.2.1 := by
  rw [w.exactRange]
  change (fun j : Fin (V.width r) => x ⟨v.2.2.1.get (Fin.cast w.size_eq.symm j),_⟩) ∈ V.legal r
  have he : (fun j : Fin (V.width r) =>
      x (⟨v.2.2.1.get (Fin.cast w.size_eq.symm j),index_bound V w _ (List.get_mem ..)⟩ : Fin N)) =
      restrict V r x := by
    funext j
    apply congrArg x
    apply Fin.ext
    change v.2.2.1.get (Fin.cast w.size_eq.symm j) = (V.index r j).val
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using w.exactIndex (Fin.cast w.size_eq.symm j)
  rwa [he]

end
end HaltingLCS.NativeOrderedViewFidelity

#print axioms HaltingLCS.NativeOrderedViewFidelity.honest_row
