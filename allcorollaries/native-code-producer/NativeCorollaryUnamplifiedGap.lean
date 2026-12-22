import NativeChartGameConsequences

set_option autoImplicit false
namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open HaltingLCS.NormalizedTiling HaltingLCS.LocalWeighted HaltingLCS.NativeLocalTemplates
open HaltingLCS.OrderedEmitValue HaltingLCS.SortedBaseRows HaltingLCS.NativePackedActive
open HaltingLCS.DesignatedCorner (HasDesignatedPeriodicTiling)
open ExplicitCompiler

noncomputable section
variable {r : ℕ} {hr : 4 < r}

theorem uniform_native_nonperiodic_active_base_gap (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ gap : ℝ, 0 < gap ∧
      ∀ {T : Wang.TileSet} {marks : Finset (Fin T.length)}, ¬ HasDesignatedPeriodicTiling T marks →
      ∀ (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A)
        (rows : Array BaseRow) (B : ℕ) [Nonempty (Fin rows.size)]
        (F : ActiveFidelity (nativeBaseLayout A P) rows B),
        entangledValue (BaseGame.game (ConcreteBaseLayout.layout rows B F.fit F.sorted)) ≤ 1-gap := by
  classical
  obtain ⟨gap,hgap,hBase⟩ := uniform_native_nonperiodic_base_gap hRank hPeriodic
  refine ⟨gap,hgap,?_⟩
  intro T marks hn A P rows B _ F
  let _ := uniformRowNonempty (nativePresentationWord A P) (nativeMarker A)
    (nativePresentationWeight A P) (nativePresentationWeight_pos A P)
  have hv := F.value_le
  have hk := hBase hn A P
  change gap ≤ 1 - entangledValue (BaseGame.game (nativeBaseLayout A P)) at hk
  linarith

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.uniform_native_nonperiodic_active_base_gap
