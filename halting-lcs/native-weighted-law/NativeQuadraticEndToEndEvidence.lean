import NativeQuadraticOutputEvidence
import NativeQuadraticRootRuntime
import NativeQuadraticEndToEndPrefix
import NativeQuadraticActualPrefixSpecification

/-! The actual degree-two compiler's evidence, built from the exact
quadric palette, concrete local packet runtime and joined occurrence law.
No replacement by an older degree-eight game. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option maxRecDepth 5500
open scoped BigOperators
namespace HaltingLCS.NativeQuadraticEndToEndEvidence
open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeQuadraticJoinedCompiler (register register_spec joinFromRegister outputData_exact RawInput)
open NativeActualRootPackets (tiles marks)
open NativeQuadraticRowRegistry NativeQuadraticOutputEvidence NativeQuadraticAnalytic
open NativeQuadraticRootRuntime NativeQuadraticRootCode
open NativeQuadraticBasisBridge (count)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt markerPair root)
open NativeQuadraticFiveEmission (coeffWire coeffWire_interpret)
open NativeCodeScopedTags (Raw Name Public identify scopeName)
open NativeCodeJoinedEmitter (codeRows liftPublicLetter)
open NativeCodeWeightedJoin (GoodRows renameWord expect)
open NativeRootRegistry (pairCode)
open NativeActualPairedRootCode (packetLabels extraInput pairedInputTag)
open LiteralTests (Root)

noncomputable section
attribute [local irreducible] NativeQuadraticJoinedCompiler.register
  NativeQuadraticJoinedCompiler.outputData
  NativeCompleteHonestCatalogue.data NativeCompleteHonestCatalogue.emit
  NativeKernelCompletePacketRuntime.packets NativeRootKernelChecks.compileInput
  NativeActualRootSelectedModel.model NativeActualRootSelectedProjections.genEquiv
  NativeQuadraticRowRegistry.rootInput NativeQuadraticRowRegistry.fractions NativeQuadraticRowRegistry.μroot
  NativeActualRootPackets.tiles NativeActualRootPackets.marks
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)
local notation "rr" => manuscriptRank
local notation "hh" => manuscriptRank_gt
local notation "T" => tiles eq es p
local notation "mk" => marks eq es p
local notation "Z" => register eq es p
local notation "rs" => (Z).1.2
local notation "mrow" => (Z).2
local notation "S" => register_spec eq es p
local notation "Q" => Root rr hh

local notation "R" => registry eq es p
local notation "L" => literalLaw eq es p
local notation "D" => (L).registry
local notation "E" => jointWire eq es p

attribute [local irreducible] NativeQuadraticRowRegistry.actualRegistryRows
  NativeWordArrays.words manuscriptRank NativeQuadraticBasisBridge.nativeBases
  NativeCompleteHonestCatalogue.catalogue
variable (q : Q)
local notation "P" => rootPacket R q
local notation "A" => actualRegistryRows T rs mrow q

private theorem rootPacket_key : P.1.1 = pairCode q := rfl

private theorem rawWidth : (rowPairRegistry R).dim = (mrow).length := (S).mark_width.symm

private theorem rootPacket_rows : codeRows P = codeAt T rs mrow q := by
  rw [packet_exact,rawPacket,rawWidth]
  unfold codeAt
  rfl

private theorem rootPacket_scope :
    P.1.2 = (NativeRootPacketWiring.origins (pairCode q,A)).map
      (fun o => NativeHonestDesignated.entry (P.2.1,o)) := by
  rw [packet_exact]
  unfold rawPacket NativeRootPacketWiring.packet NativeHonestDesignated.scope
  rfl

private theorem scope_entries (x : Raw × Public) :
    x ∈ P.1.2 ↔ ∃ i, x = publicEntry L (codeEncode eq es p) q i := by
  let z := (pairCode q,A)
  have hAt (i : Fin (A).length) :
      NativeHonestDesignated.entry (P.2.1,NativeRootPacketWiring.origin (pairCode q,(A).get i,i.val)) =
        publicEntry L (codeEncode eq es p) q i := by
    have hc : coeffWire T ((D).label q i) = ((A).get i).1 :=
      coeffWire_interpret T _ ((R).widthExact q _ (List.get_mem A i))
    have hDest : codeEncode eq es p q (codeDesignated D q i) =
        identify (P.2.1,pairedInputTag i.val) := chartName R q i
    change (identify (P.2.1,pairedInputTag i.val),
      (Sum.inl ((pairCode q).1,(pairCode q).2,((A).get i).1) : Public)) =
      (codeEncode eq es p q (codeDesignated D q i),
        (Sum.inl ((pairCode q).1,(pairCode q).2,coeffWire T ((D).label q i)) : Public))
    exact Prod.ext hDest.symm (congrArg (fun a => (Sum.inl ((pairCode q).1,(pairCode q).2,a) : Public)) hc.symm)
  have hOrigins : NativeRootPacketWiring.origins z =
      List.ofFn (fun i : Fin (A).length => NativeRootPacketWiring.origin (pairCode q,(A).get i,i.val)) := by
    apply List.ext_getElem (by simp [NativeRootPacketWiring.origins,z])
    intro j hj hk
    rw [List.getElem_ofFn]
    exact NativeRootPacketWiring.origins_at z ⟨j,by simpa [NativeRootPacketWiring.origins,z] using hj⟩
  let f := fun o : NativeHonestDesignated.Origin => NativeHonestDesignated.entry (P.2.1,o)
  let g := fun i : Fin (A).length => NativeRootPacketWiring.origin (pairCode q,(A).get i,i.val)
  have hList : P.1.2 = List.ofFn (fun i : Fin (A).length => publicEntry L (codeEncode eq es p) q i) :=
    (rootPacket_scope eq es p q).trans
      ((congrArg (List.map f) hOrigins).trans
        ((List.map_ofFn (f := g) (g := f)).trans (congrArg List.ofFn (funext hAt))))
  exact (congrArg (fun l : List (Raw × Public) => x ∈ l) hList).to_iff.trans
    (List.mem_ofFn.trans (exists_congr (fun _ => eq_comm)))

theorem root_certificate :
    (GoodRows (NativeQuadraticOutputEvidence.SentWord L E) (codeAt T rs mrow q).1 ∧
      GoodRows (NativeQuadraticOutputEvidence.SentWord L E) (codeAt T rs mrow q).2) ∧
    (∀ c : NativeCodeWeightedJoin.Word Name → ℚ,
      (expect c (codeAt T rs mrow q).1 + expect c (codeAt T rs mrow q).2) / 2 =
        ∑ w : CodeWord D q, codeWeight D (L).rational q w *
          c (renameWord E (codeWord D q w))) := by
  obtain ⟨hPublic,hPrivate⟩ := scope_find_from_entries P L (codeEncode eq es p) q
    (scope_entries eq es p q)
  have hScope (g : Generator (packetLabels P)) :
      scopeName (P.1,NativeCodeExtras.genOf (extraInput P) g) =
        readName P L (codeEncode eq es p) q (chart R q) g := by
    rw [← encode_chart R q g]
    exact scoped_code_generator P L (codeEncode eq es p) q (rootPacket_key eq es p q)
      hPublic hPrivate (chart R q g)
  have hModel : codeLaw D q = ((occurrences R q).completed P).map
      (chartWordEquiv P L q (chart R q)) := chartLaw R q
  have h := codeRows_certificate P (occurrences R q) L (codeEncode eq es p) q
    (chart R q) hModel hScope
  rw [rootPacket_rows eq es p q] at h
  exact h

def components : NumericComponents L E (joinFromRegister ((count T,rs),mrow)) := by
  apply numericComponentsOfRootCertificates T L E rs mrow
  · exact nativeLiteralBranch_good T rs (S).width_eq (S).rows_correct mrow (S).mark_width
      mk (S).mark_correct (actualModels R) (codeEncode eq es p)
  · exact nativeLiteralBranch_cost T rs (S).width_eq (S).rows_correct mrow (S).mark_width
      mk (S).mark_correct (actualModels R) (codeEncode eq es p)
  · exact fun q => (root_certificate eq es p q).1
  · exact fun q => (root_certificate eq es p q).2

theorem numeric : NumericLawEvidence L E (NativeRevisionQuadraticCompiler.z eq es p).1 := by
  rw [outputExact eq es p]
  exact assembleNumericEvidence L E _ (components eq es p)

theorem marker_exact :
    renameWord E (jointMarker L) = (NativeRevisionQuadraticCompiler.z eq es p).2 := by
  rw [outputExact eq es p]
  exact exact_emitted_marker T rs (S).width_eq (S).rows_correct mrow (S).mark_width mk
    (S).mark_correct (actualModels R) (codeEncode eq es p)

def evidence : NativeRevisionQuadraticCompiler.ActualOutputEvidence eq es p :=
  outputEvidenceOfNumeric eq es p L E (numeric eq es p) (marker_exact eq es p)

#print axioms evidence
end
end HaltingLCS.NativeQuadraticEndToEndEvidence
