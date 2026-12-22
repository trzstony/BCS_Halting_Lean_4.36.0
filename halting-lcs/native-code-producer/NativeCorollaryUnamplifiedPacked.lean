import NativeRuntimeToHaltingLCS
import NativeActualAllRootEvidence
import NativeCorollaryBaseSerializer
import NativeCorollaryUnamplifiedGap

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
namespace HaltingLCS.NativeHaltingLCSSpecification
namespace Packed

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeActualRootPackets NativeBasisParametricJoint NativeLocalTemplates
open NativeCodeScopedTags (encName)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open NativeRowSyntax NativeRowEmitter NativePackedActive SortedBaseRows
open ExplicitCompiler ConcreteBaseLayout LocalWeighted

noncomputable section
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns)

attribute [local irreducible] outputData tiles marks
private theorem compileEncodedCompactBase_polytime (enc : NativeCodeScopedTags.Name ↪ List Bool) :
    ComputableInPolyTime (compileCompactBase 10 ∘ digitize enc)
      (encSourceInput enc) (encList rowEncoding) :=
  (compileCompactBase_polytime 10).comp (digitize_polytime enc)

def unamplifiedCompiler (p : RawInput) := compileCompactBase 10 (SignedOutput eq es p)

private theorem outputData_polytime :
    ComputableInPolyTime (outputData eq es) encRaw NativeCodeJoinedEmitter.encOutput := by
  unfold outputData
  exact fromPaired_polytime eq es NativeKernelCompletePacketRuntime.packets_polytime
    NativeCompleteHonestCatalogue.catalogue_polytime

theorem unamplifiedCompiler_polytime :
    ComputableInPolyTime (unamplifiedCompiler eq es) encRaw (encList rowEncoding) :=
  (compileEncodedCompactBase_polytime encName).comp (outputData_polytime eq es)

inductive BasePromise (out : Array BaseRow) (gap : ℝ) (yes : Prop) : Prop
  | intro (B : ℕ) (fit : Fits out B) (sorted : Sorted out)
      (N : Nonempty (Fin out.size)) :
      (yes → ∃ d, 0 < d ∧ Nonempty (BaseGame.OperatorSolution
        (ConcreteBaseLayout.layout out B fit sorted) d)) →
      (let _ := N; ¬ yes → entangledValue (BaseGame.game
        (ConcreteBaseLayout.layout out B fit sorted)) ≤ 1-gap) →
      BasePromise out gap yes

private theorem compact_base_endpoints {r : ℕ} {hr : 4 < r}
    (hRank : 10^(12 : ℕ) ≤ r) (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ gap : ℝ, 0 < gap ∧
      ∀ {T : Wang.TileSet} {marks : Finset (Fin T.length)}
      (A : NativeLiteralLaw T r hr marks)
      (P : NativeOccurrencePacket A) (x : SignedInput)
      (_h : ∀ y ∈ x.1, 2 * y.1.length ≤ 10) (_hs : 4 * x.2.length + 3 ≤ 10)
      (_hv : ∀ y ∈ x.1, ValidMass y.2)
      (_F : NativeSemanticCompactFidelity A P 10 x),
      BasePromise (sortAll (baseArray (compileCompactBase 10 x))) gap
        (DesignatedCorner.HasDesignatedPeriodicTiling T marks) := by
  classical
  obtain ⟨gap,hgap,hNeg⟩ := uniform_native_nonperiodic_active_base_gap hRank hPeriodic
  refine ⟨gap,hgap,?_⟩
  intro T marks A P x h hs hv F
  let raw := literalCopyArray (NativeCompactRows 10 x)
  let c := sortAll raw
  let G : ActiveFidelity (nativeBaseLayout A P) c (NativeCompactNames 10 x) := F.copiedActive
  let hSource := uniformRowNonempty (nativePresentationWord A P) (nativeMarker A)
    (nativePresentationWeight A P) (nativePresentationWeight_pos A P)
  let hc : Nonempty (Fin c.size) := ⟨G.rowEquiv.symm (Classical.choice hSource)⟩
  let _ : Nonempty (Fin c.size) := hc
  have er : baseArray (compileCompactBase 10 x) = raw :=
    compileCompactBase_exact 10 x h hs hv
  refine Eq.mpr (congrArg (fun a => BasePromise (sortAll a) gap _) er) ?_
  refine BasePromise.intro _ G.fit G.sorted hc ?_ ?_
  · intro hp
    obtain ⟨d,hd,⟨O⟩⟩ := nativeBaseOperator_of_periodic A P hp
    exact ⟨d,hd,⟨HaltingLCS.Positive.renameOperator _ _ G.rowEquiv G.nameEmbedding
      G.support_eq G.rhs_eq O⟩⟩
  · intro _ hn
    exact hNeg hn A P c _ G

private theorem BasePromise.transportYes {out : Array BaseRow} {gap : ℝ} {p q : Prop}
    (h : p ↔ q) (H : BasePromise out gap p) : BasePromise out gap q := by
  rw [← propext h]
  exact H

theorem unamplifiedCompiler_correct_of_evidence
    (E : ∀ p, RuntimeEvidence eq es p) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ p : RawInput,
      BasePromise (sortAll (baseArray (unamplifiedCompiler eq es p))) gap (halts p) := by
  classical
  obtain ⟨gap,hgap,h⟩ := compact_base_endpoints
    (show 10^(12 : ℕ) ≤ manuscriptRank from le_rfl)
    (actual_rounded_periodic_transfer manuscriptRank manuscriptRank_gt)
  refine ⟨gap,hgap,?_⟩
  intro p
  let C := E p
  have hc := h C.law (evidencePacket C) (SignedOutput eq es p)
    (outputWords_short C) (outputMarker_short C) (outputMass_valid C) (outputFidelity C)
  exact hc.transportYes (halts_iff_periodic eq es p).symm

theorem unamplifiedCompiler_correct :
    ∃ gap : ℝ, 0 < gap ∧ ∀ p : RawInput,
      BasePromise (sortAll (baseArray (unamplifiedCompiler eq es p))) gap (halts p) :=
  unamplifiedCompiler_correct_of_evidence eq es
    (NativeActualAllRootEvidence.runtimeEvidence eq es)

end
end Packed
end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.Packed.unamplifiedCompiler_polytime
#print axioms HaltingLCS.NativeHaltingLCSSpecification.Packed.unamplifiedCompiler_correct
