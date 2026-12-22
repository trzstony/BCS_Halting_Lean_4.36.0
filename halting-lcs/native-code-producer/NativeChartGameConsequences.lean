import NativeGeneralLawBundle
import OrderedEmitValue
import LiteralCoefficientBounds

/-! Use the finite-model and nonperiodic-tiling arguments directly on
the tile enumeration actually emitted by the machine prefix, without
identifying it with a differently ordered abstract tile alphabet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
namespace HaltingLCS.NativeBasisParametricJoint

open Matrix Turing Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.NormalizedTiling HaltingLCS.DetectingSupport HaltingLCS.DesignatedCorner
open HaltingLCS.LocalWeighted HaltingLCS.OrderedEmitValue
open HaltingLCS.LiteralTests (markerPair relationSet)
open HaltingLCSRootWords HaltingLCSFiniteMatrixRoots HaltingLCSExtendSplits
open HaltingLCS.NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open HaltingLCS.NativeBasisParametricFive
open QuantumParallelRepetition ExplicitCompiler SlofstraSixRows

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}
local instance (D : PairRegistry T r hr) : DecidableEq (JointName D) := Classical.decEq _

theorem nativeFiniteModel_of_periodic (A : NativeLiteralLaw T r hr marks)
    (hperiod : HasDesignatedPeriodicTiling T marks) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (u : JointName A.registry → G),
      (∀ a : JointTicket A.registry A.bases,
        value u (jointWord A.registry A.bases A.literal a) = 1) ∧
        value u (nativeMarker A) ≠ 1 := by
  classical
  obtain ⟨B,hB,hAlg,hFin,φ,hmarker,hrel⟩ :=
    (designated_periodic_iff_finite_relator_model T marks).mp hperiod
  let : Ring B := hB
  let : Algebra (ZMod 2) B := hAlg
  let : Finite B := hFin
  let : Fintype B := Fintype.ofFinite B
  let ψ := φ.comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.toAlgHom
  have hkill (a : Coeff (T := T)) (ha : a ∈ relationSet T) : ψ a = 0 := by
    obtain ⟨s,rfl⟩ := ha
    exact kills_literal_span T φ hrel s.val s.property
  have hm : ψ (literalMarker marks).val ≠ 0 := by
    change φ (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm ((literalMarker marks).val)) ≠ 0
    rw [literal_marker_value]
    exact hmarker
  let : Finite (Matrix (Index r) (Index r) B)ˣ :=
    Finite.of_injective Units.val Units.val_injective
  let u := jointAssignment A.registry ψ.toRingHom
  refine ⟨_,inferInstance,inferInstance,u,?_,?_⟩
  · exact jointWord_value A.registry A.bases ψ.toRingHom hkill A.literal A.interpret
  · rw [nativeMarker_value]
    change coeffRoot ψ.toRingHom (markerPair r hr).val.1 (markerPair r hr).val.2
      (markerPair r hr).property.1 ((A.registry.label (markerPair r hr) A.markIndex).val) ≠ 1
    rw [A.markLabel]
    exact coeffRoot_marker ψ.toRingHom (markerPair r hr).property.1 _ hm

theorem nativeBaseOperator_of_periodic (A : NativeLiteralLaw T r hr marks)
    (P : NativeOccurrencePacket A) (hperiod : HasDesignatedPeriodicTiling T marks) :
    ∃ m, 0 < m ∧ Nonempty (BaseGame.OperatorSolution (nativeBaseLayout A P) m) := by
  obtain ⟨G,hG,hF,u,hWord,hMark⟩ := nativeFiniteModel_of_periodic A hperiod
  let : Group G := hG
  let : Finite G := hF
  apply quotient_uniform_operator_solution _ _ _ u
  · intro i
    obtain ⟨a,ha⟩ := (P.relator i).property
    change value u (P.relator i).val = 1
    rw [← ha]
    exact hWord a
  · exact hMark

theorem uniform_native_nonperiodic_base_gap (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ gap : ℝ, 0 < gap ∧
      ∀ {T : Wang.TileSet} {marks : Finset (Fin T.length)}, ¬ HasDesignatedPeriodicTiling T marks →
      ∀ (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A),
        gap ≤ 1 - entangledValue (nativeBaseGame A P) := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_native_separation hRank hPeriodic
  let gap := localGap (uniformBound 5) δ / 2
  refine ⟨gap,div_pos (localGap_pos _ (uniformBound_positive 5) δ hδ) (by norm_num),?_⟩
  intro T marks hn A P
  have hAssign : NativeAssignmentGap A δ := by
    intro D _ _ _ u hu
    let b := bodyFromNativeAssignment A u hu
    rw [← bodyFromNativeAssignment_defect A u hu]
    exact hSep ⟨T,marks,hn,b⟩
  have h := (native_base_value_gap A P δ hδ hAssign).2
  change entangledValue (nativeBaseGame A P) ≤ 1 - gap at h
  linarith only [h]

local instance (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A) :
    Nonempty (uniformRow (nativePresentationWord A P) (nativeMarker A) (nativePresentationWeight A P)) :=
  uniformRowNonempty _ _ _ (nativePresentationWeight_pos A P)

theorem uniform_native_nonperiodic_active_9135 (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {T : Wang.TileSet} {marks : Finset (Fin T.length)}, ¬ HasDesignatedPeriodicTiling T marks →
      ∀ (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A)
        (rows : Array BaseRow) (B : ℕ) [Nonempty (Fin rows.size)]
        (F : HaltingLCS.NativePackedActive.ActiveFidelity (nativeBaseLayout A P) rows B),
        entangledValue (emittedGame rows B F.fit F.sorted k) ≤ (9135 / 10000 : ℝ) := by
  obtain ⟨gap,hgap,hBase⟩ := uniform_native_nonperiodic_base_gap hRank hPeriodic
  obtain ⟨k,hk,hAmp⟩ := uniform_literal_comparison_9135_of_base_gap gap hgap
  refine ⟨k,hk,?_⟩
  intro T marks hn A P rows B _ F
  apply hAmp rows B F.fit F.sorted
  exact (hBase hn A P).trans (sub_le_sub_left F.value_le 1)

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.nativeFiniteModel_of_periodic
#print axioms HaltingLCS.NativeBasisParametricJoint.nativeBaseOperator_of_periodic
#print axioms HaltingLCS.NativeBasisParametricJoint.uniform_native_nonperiodic_active_9135
